// Independent full-width mathematical reference.
module spec #(parameter NX=3, NY=3, SX=0, SY=0)
 (input [NX-1:0] x, input [NY-1:0] y, output [NX+NY-1:0] p);
  wire signed [NX+NY-1:0] a = {{NY{SX ? x[NX-1] : 1'b0}}, x};
  wire signed [NX+NY-1:0] b = {{NX{SY ? y[NY-1] : 1'b0}}, y};
  assign p = a * b;
endmodule

// Each nibble selects the multiplicand bits in one row.
module masked #(parameter [11:0] M=0)
 (input [3:0] x, input [2:0] y, output [5:0] p);
  wire [7:0] a = y[0] ? (x & M[3:0]) : 0;
  wire [7:0] b = y[1] ? (x & M[7:4]) : 0;
  wire [7:0] c = y[2] ? (x & M[11:8]) : 0;
  wire [7:0] sum = a + (b << 1) + (c << 2);
  assign p = sum[5:0];
endmodule
