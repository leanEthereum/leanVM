SECTIONS {
  .alloc_entry : { KEEP(*(.text._RNvCsGIExRX8pES_7___rustc12___rust_alloc)) } :code
  .alloc_zeroed_entry : { KEEP(*(.text._RNvCsGIExRX8pES_7___rustc19___rust_alloc_zeroed)) } :code
  alloc_entry = ADDR(.alloc_entry);
  alloc_zeroed_entry = ADDR(.alloc_zeroed_entry);
} INSERT BEFORE .text;

SECTIONS {
  .rela.text : { *(.rela.text) } :ro
  .alloc_next ALIGN(0x1000) : { KEEP(*(.data._ZN7x1entry7runtime4NEXT17h6b462ab609bd49c9E.0)) } :data
  alloc_next = ADDR(.alloc_next);
  ASSERT(SIZEOF(.rela.text) == 0, "Unexpected text relocations")
} INSERT BEFORE .data;
