# expect: compile-error a tab in the indentation
# A tab-indented body: the parser refuses it rather than mis-nest blocks silently.
from snark_lib import *

def main():
	x = GEN
	return
