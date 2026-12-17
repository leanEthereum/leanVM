//! Public linear algebra on the messages of the complete stable reduction.

include!(concat!(env!("OUT_DIR"), "/lib.rs"));

mod list;
mod response;
mod wire;

fn main() {
    parallel::set_num_threads(1);
    response::run();
}
