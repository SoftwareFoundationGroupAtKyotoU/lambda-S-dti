#include "runtime.h"
#include "stdlib_io.h"

/* ---- core implementations ---- */

static inline value _core_print_int(value cls, value v) {
	(void)cls;
	printf("%ld", v);
	return 0;
}
DEF_UNARY(print_int, _core_print_int)

static inline value _core_print_bool(value cls, value v) {
	(void)cls;
	int64_t i = v;
	if (i == 1) {
		printf("true");
	} else if (i == 0) {
		printf("false");
	} else {
		runtime_error("error: not boolean value is applied to print_bool\n");
	}
	return 0;
}
DEF_UNARY(print_bool, _core_print_bool)

static inline value _core_print_newline(value cls, value v) {
	(void)cls;
	int64_t i = v;
	if (i == 0) {
		printf("\n");
	} else {
		runtime_error("error: not unit value is applied to print_newline\n");
	}
	return 0;
}
DEF_UNARY(print_newline, _core_print_newline)

static inline value _core_print_float(value cls, value v) {
	(void)cls;
	printf("%lf", to_double(v));
	return 0;
}
DEF_UNARY(print_float, _core_print_float)

static inline value _core_print_string(value cls, value v) {
	(void)cls;
	printf("%s", (char*)v);
	return 0;
}
DEF_UNARY(print_string, _core_print_string)

static inline value _core_print_char(value cls, value v) {
	(void)cls;
	putchar((int)v);
	return 0;
}
DEF_UNARY(print_char, _core_print_char)

static inline value _core_read_int(value cls, value v) {
	(void)cls;
	value retv;
	int64_t i = v;
	if (i == 0) {
		if (scanf("%ld", &retv) != 1) {
			runtime_error("Error: Input format error or EOF.\n");
		}
	} else {
		runtime_error("error: not unit value is applied to read_int\n");
	}
	return retv;
}
DEF_UNARY(read_int, _core_read_int)

static inline value _core_read_float(value cls, value v) {
	(void)cls;
	double retv;
	int64_t i = v;
	if (i == 0) {
		if (scanf("%lf", &retv) != 1) {
			runtime_error("Error: Input format error or EOF.\n");
		}
	} else {
		runtime_error("error: not unit value is applied to read_float\n");
	}
	return of_double(retv);
}
DEF_UNARY(read_float, _core_read_float)

static inline value _core_read_char(value cls, value v) {
	(void)cls;
	int64_t i = v;
	if (i != 0) {
		runtime_error("error: not unit value is applied to read_char\n");
	}
	int c = getchar();
	if (c == EOF) {
		runtime_error("Error: Input format error or EOF.\n");
	}
	return (value)c;
}
DEF_UNARY(read_char, _core_read_char)

static inline value _core_exit_ml(value cls, value v) {
	(void)cls;
	exit((int)v);
}
DEF_UNARY(exit_ml, _core_exit_ml)

STDLIB_IO_UNARY_LIST(STDLIB_TABLE)

STDLIB_IO_UNARY_LIST(STDLIB_EXPORT)
