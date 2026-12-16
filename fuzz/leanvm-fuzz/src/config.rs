//! `campaign.toml`, compiled in: each target's codec, timeout and memory limit.

use crate::Target;

const CAMPAIGN: &str = include_str!("../../campaign.toml");

/// `targets.<target>.<key>`, else `campaign.<key>`, as TOML prints it (strings unquoted).
pub fn value(target: &str, key: &str) -> Option<String> {
    let table: toml::Table = CAMPAIGN.parse().expect("campaign.toml parses");
    let pick = |path: [&str; 2]| -> Option<toml::Value> {
        let mut node = table.get(path[0])?;
        if !path[1].is_empty() {
            node = node.get(path[1])?;
        }
        node.get(key).cloned()
    };
    let found = pick(["targets", target]).or_else(|| pick(["campaign", ""]))?;
    Some(match found {
        toml::Value::String(s) => s,
        other => other.to_string(),
    })
}

/// The target's codec name in `campaign.toml`.
pub fn codec(target: Target) -> String {
    value(target.name(), "codec").expect("campaign.toml names every target's codec")
}

/// The target's memory limit in GiB in `campaign.toml`.
pub fn rlimit_gb(target: Target) -> u64 {
    value(target.name(), "rlimit_gb")
        .and_then(|v| v.parse().ok())
        .unwrap_or(12)
}
