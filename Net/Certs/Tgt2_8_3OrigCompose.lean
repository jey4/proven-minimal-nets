module
/- Composes the block-wise Orig steps for cgt2_8_3 into the full
subsequence fact. Every step theorem is imported by name; the
proof below only rewrites syntactically — the kernel never
reduces the database here. -/
public import Net.CertsLoader
public import Net.Certs.Tgt2_8_3_Data
public import Net.Certs.Tgt2_8_3OrigG00
public import Net.Certs.Tgt2_8_3OrigG01
public import Net.Certs.Tgt2_8_3OrigG02
public import Net.Certs.Tgt2_8_3OrigG03
public import Net.Certs.Tgt2_8_3OrigG04
public import Net.Certs.Tgt2_8_3OrigG05
public import Net.Certs.Tgt2_8_3OrigG06
public import Net.Certs.Tgt2_8_3OrigG07
public import Net.Certs.Tgt2_8_3OrigG08
public import Net.Certs.Tgt2_8_3OrigG09
public import Net.Certs.Tgt2_8_3OrigG10

@[expose] public section

namespace Net

namespace cgt2_8_3

set_option maxHeartbeats 0 in
/- The explicit block chain of `encode 8 3 (gt2 (Nat.div 8 2))`. -/
def b260 : List (List Rup.Clause) := [[[Net.trueLit]]]
def b259 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 255 :: cgt2_8_3.b260
def b258 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 254 :: cgt2_8_3.b259
def b257 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 253 :: cgt2_8_3.b258
def b256 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 252 :: cgt2_8_3.b257
def b255 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 251 :: cgt2_8_3.b256
def b254 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 250 :: cgt2_8_3.b255
def b253 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 249 :: cgt2_8_3.b254
def b252 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 248 :: cgt2_8_3.b253
def b251 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 247 :: cgt2_8_3.b252
def b250 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 246 :: cgt2_8_3.b251
def b249 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 245 :: cgt2_8_3.b250
def b248 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 244 :: cgt2_8_3.b249
def b247 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 243 :: cgt2_8_3.b248
def b246 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 242 :: cgt2_8_3.b247
def b245 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 241 :: cgt2_8_3.b246
def b244 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 240 :: cgt2_8_3.b245
def b243 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 239 :: cgt2_8_3.b244
def b242 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 238 :: cgt2_8_3.b243
def b241 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 237 :: cgt2_8_3.b242
def b240 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 236 :: cgt2_8_3.b241
def b239 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 235 :: cgt2_8_3.b240
def b238 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 234 :: cgt2_8_3.b239
def b237 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 233 :: cgt2_8_3.b238
def b236 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 232 :: cgt2_8_3.b237
def b235 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 231 :: cgt2_8_3.b236
def b234 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 230 :: cgt2_8_3.b235
def b233 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 229 :: cgt2_8_3.b234
def b232 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 228 :: cgt2_8_3.b233
def b231 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 227 :: cgt2_8_3.b232
def b230 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 226 :: cgt2_8_3.b231
def b229 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 225 :: cgt2_8_3.b230
def b228 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 224 :: cgt2_8_3.b229
def b227 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 223 :: cgt2_8_3.b228
def b226 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 222 :: cgt2_8_3.b227
def b225 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 221 :: cgt2_8_3.b226
def b224 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 220 :: cgt2_8_3.b225
def b223 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 219 :: cgt2_8_3.b224
def b222 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 218 :: cgt2_8_3.b223
def b221 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 217 :: cgt2_8_3.b222
def b220 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 216 :: cgt2_8_3.b221
def b219 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 215 :: cgt2_8_3.b220
def b218 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 214 :: cgt2_8_3.b219
def b217 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 213 :: cgt2_8_3.b218
def b216 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 212 :: cgt2_8_3.b217
def b215 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 211 :: cgt2_8_3.b216
def b214 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 210 :: cgt2_8_3.b215
def b213 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 209 :: cgt2_8_3.b214
def b212 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 208 :: cgt2_8_3.b213
def b211 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 207 :: cgt2_8_3.b212
def b210 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 206 :: cgt2_8_3.b211
def b209 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 205 :: cgt2_8_3.b210
def b208 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 204 :: cgt2_8_3.b209
def b207 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 203 :: cgt2_8_3.b208
def b206 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 202 :: cgt2_8_3.b207
def b205 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 201 :: cgt2_8_3.b206
def b204 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 200 :: cgt2_8_3.b205
def b203 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 199 :: cgt2_8_3.b204
def b202 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 198 :: cgt2_8_3.b203
def b201 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 197 :: cgt2_8_3.b202
def b200 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 196 :: cgt2_8_3.b201
def b199 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 195 :: cgt2_8_3.b200
def b198 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 194 :: cgt2_8_3.b199
def b197 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 193 :: cgt2_8_3.b198
def b196 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 192 :: cgt2_8_3.b197
def b195 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 191 :: cgt2_8_3.b196
def b194 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 190 :: cgt2_8_3.b195
def b193 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 189 :: cgt2_8_3.b194
def b192 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 188 :: cgt2_8_3.b193
def b191 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 187 :: cgt2_8_3.b192
def b190 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 186 :: cgt2_8_3.b191
def b189 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 185 :: cgt2_8_3.b190
def b188 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 184 :: cgt2_8_3.b189
def b187 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 183 :: cgt2_8_3.b188
def b186 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 182 :: cgt2_8_3.b187
def b185 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 181 :: cgt2_8_3.b186
def b184 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 180 :: cgt2_8_3.b185
def b183 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 179 :: cgt2_8_3.b184
def b182 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 178 :: cgt2_8_3.b183
def b181 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 177 :: cgt2_8_3.b182
def b180 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 176 :: cgt2_8_3.b181
def b179 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 175 :: cgt2_8_3.b180
def b178 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 174 :: cgt2_8_3.b179
def b177 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 173 :: cgt2_8_3.b178
def b176 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 172 :: cgt2_8_3.b177
def b175 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 171 :: cgt2_8_3.b176
def b174 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 170 :: cgt2_8_3.b175
def b173 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 169 :: cgt2_8_3.b174
def b172 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 168 :: cgt2_8_3.b173
def b171 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 167 :: cgt2_8_3.b172
def b170 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 166 :: cgt2_8_3.b171
def b169 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 165 :: cgt2_8_3.b170
def b168 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 164 :: cgt2_8_3.b169
def b167 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 163 :: cgt2_8_3.b168
def b166 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 162 :: cgt2_8_3.b167
def b165 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 161 :: cgt2_8_3.b166
def b164 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 160 :: cgt2_8_3.b165
def b163 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 159 :: cgt2_8_3.b164
def b162 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 158 :: cgt2_8_3.b163
def b161 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 157 :: cgt2_8_3.b162
def b160 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 156 :: cgt2_8_3.b161
def b159 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 155 :: cgt2_8_3.b160
def b158 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 154 :: cgt2_8_3.b159
def b157 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 153 :: cgt2_8_3.b158
def b156 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 152 :: cgt2_8_3.b157
def b155 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 151 :: cgt2_8_3.b156
def b154 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 150 :: cgt2_8_3.b155
def b153 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 149 :: cgt2_8_3.b154
def b152 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 148 :: cgt2_8_3.b153
def b151 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 147 :: cgt2_8_3.b152
def b150 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 146 :: cgt2_8_3.b151
def b149 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 145 :: cgt2_8_3.b150
def b148 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 144 :: cgt2_8_3.b149
def b147 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 143 :: cgt2_8_3.b148
def b146 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 142 :: cgt2_8_3.b147
def b145 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 141 :: cgt2_8_3.b146
def b144 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 140 :: cgt2_8_3.b145
def b143 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 139 :: cgt2_8_3.b144
def b142 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 138 :: cgt2_8_3.b143
def b141 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 137 :: cgt2_8_3.b142
def b140 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 136 :: cgt2_8_3.b141
def b139 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 135 :: cgt2_8_3.b140
def b138 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 134 :: cgt2_8_3.b139
def b137 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 133 :: cgt2_8_3.b138
def b136 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 132 :: cgt2_8_3.b137
def b135 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 131 :: cgt2_8_3.b136
def b134 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 130 :: cgt2_8_3.b135
def b133 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 129 :: cgt2_8_3.b134
def b132 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 128 :: cgt2_8_3.b133
def b131 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 127 :: cgt2_8_3.b132
def b130 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 126 :: cgt2_8_3.b131
def b129 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 125 :: cgt2_8_3.b130
def b128 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 124 :: cgt2_8_3.b129
def b127 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 123 :: cgt2_8_3.b128
def b126 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 122 :: cgt2_8_3.b127
def b125 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 121 :: cgt2_8_3.b126
def b124 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 120 :: cgt2_8_3.b125
def b123 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 119 :: cgt2_8_3.b124
def b122 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 118 :: cgt2_8_3.b123
def b121 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 117 :: cgt2_8_3.b122
def b120 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 116 :: cgt2_8_3.b121
def b119 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 115 :: cgt2_8_3.b120
def b118 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 114 :: cgt2_8_3.b119
def b117 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 113 :: cgt2_8_3.b118
def b116 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 112 :: cgt2_8_3.b117
def b115 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 111 :: cgt2_8_3.b116
def b114 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 110 :: cgt2_8_3.b115
def b113 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 109 :: cgt2_8_3.b114
def b112 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 108 :: cgt2_8_3.b113
def b111 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 107 :: cgt2_8_3.b112
def b110 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 106 :: cgt2_8_3.b111
def b109 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 105 :: cgt2_8_3.b110
def b108 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 104 :: cgt2_8_3.b109
def b107 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 103 :: cgt2_8_3.b108
def b106 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 102 :: cgt2_8_3.b107
def b105 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 101 :: cgt2_8_3.b106
def b104 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 100 :: cgt2_8_3.b105
def b103 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 99 :: cgt2_8_3.b104
def b102 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 98 :: cgt2_8_3.b103
def b101 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 97 :: cgt2_8_3.b102
def b100 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 96 :: cgt2_8_3.b101
def b99 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 95 :: cgt2_8_3.b100
def b98 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 94 :: cgt2_8_3.b99
def b97 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 93 :: cgt2_8_3.b98
def b96 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 92 :: cgt2_8_3.b97
def b95 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 91 :: cgt2_8_3.b96
def b94 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 90 :: cgt2_8_3.b95
def b93 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 89 :: cgt2_8_3.b94
def b92 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 88 :: cgt2_8_3.b93
def b91 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 87 :: cgt2_8_3.b92
def b90 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 86 :: cgt2_8_3.b91
def b89 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 85 :: cgt2_8_3.b90
def b88 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 84 :: cgt2_8_3.b89
def b87 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 83 :: cgt2_8_3.b88
def b86 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 82 :: cgt2_8_3.b87
def b85 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 81 :: cgt2_8_3.b86
def b84 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 80 :: cgt2_8_3.b85
def b83 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 79 :: cgt2_8_3.b84
def b82 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 78 :: cgt2_8_3.b83
def b81 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 77 :: cgt2_8_3.b82
def b80 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 76 :: cgt2_8_3.b81
def b79 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 75 :: cgt2_8_3.b80
def b78 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 74 :: cgt2_8_3.b79
def b77 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 73 :: cgt2_8_3.b78
def b76 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 72 :: cgt2_8_3.b77
def b75 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 71 :: cgt2_8_3.b76
def b74 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 70 :: cgt2_8_3.b75
def b73 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 69 :: cgt2_8_3.b74
def b72 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 68 :: cgt2_8_3.b73
def b71 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 67 :: cgt2_8_3.b72
def b70 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 66 :: cgt2_8_3.b71
def b69 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 65 :: cgt2_8_3.b70
def b68 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 64 :: cgt2_8_3.b69
def b67 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 63 :: cgt2_8_3.b68
def b66 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 62 :: cgt2_8_3.b67
def b65 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 61 :: cgt2_8_3.b66
def b64 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 60 :: cgt2_8_3.b65
def b63 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 59 :: cgt2_8_3.b64
def b62 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 58 :: cgt2_8_3.b63
def b61 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 57 :: cgt2_8_3.b62
def b60 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 56 :: cgt2_8_3.b61
def b59 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 55 :: cgt2_8_3.b60
def b58 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 54 :: cgt2_8_3.b59
def b57 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 53 :: cgt2_8_3.b58
def b56 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 52 :: cgt2_8_3.b57
def b55 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 51 :: cgt2_8_3.b56
def b54 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 50 :: cgt2_8_3.b55
def b53 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 49 :: cgt2_8_3.b54
def b52 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 48 :: cgt2_8_3.b53
def b51 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 47 :: cgt2_8_3.b52
def b50 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 46 :: cgt2_8_3.b51
def b49 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 45 :: cgt2_8_3.b50
def b48 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 44 :: cgt2_8_3.b49
def b47 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 43 :: cgt2_8_3.b48
def b46 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 42 :: cgt2_8_3.b47
def b45 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 41 :: cgt2_8_3.b46
def b44 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 40 :: cgt2_8_3.b45
def b43 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 39 :: cgt2_8_3.b44
def b42 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 38 :: cgt2_8_3.b43
def b41 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 37 :: cgt2_8_3.b42
def b40 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 36 :: cgt2_8_3.b41
def b39 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 35 :: cgt2_8_3.b40
def b38 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 34 :: cgt2_8_3.b39
def b37 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 33 :: cgt2_8_3.b38
def b36 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 32 :: cgt2_8_3.b37
def b35 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 31 :: cgt2_8_3.b36
def b34 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 30 :: cgt2_8_3.b35
def b33 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 29 :: cgt2_8_3.b34
def b32 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 28 :: cgt2_8_3.b33
def b31 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 27 :: cgt2_8_3.b32
def b30 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 26 :: cgt2_8_3.b31
def b29 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 25 :: cgt2_8_3.b30
def b28 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 24 :: cgt2_8_3.b29
def b27 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 23 :: cgt2_8_3.b28
def b26 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 22 :: cgt2_8_3.b27
def b25 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 21 :: cgt2_8_3.b26
def b24 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 20 :: cgt2_8_3.b25
def b23 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 19 :: cgt2_8_3.b24
def b22 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 18 :: cgt2_8_3.b23
def b21 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 17 :: cgt2_8_3.b22
def b20 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 16 :: cgt2_8_3.b21
def b19 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 15 :: cgt2_8_3.b20
def b18 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 14 :: cgt2_8_3.b19
def b17 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 13 :: cgt2_8_3.b18
def b16 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 12 :: cgt2_8_3.b17
def b15 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 11 :: cgt2_8_3.b16
def b14 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 10 :: cgt2_8_3.b15
def b13 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 9 :: cgt2_8_3.b14
def b12 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 8 :: cgt2_8_3.b13
def b11 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 7 :: cgt2_8_3.b12
def b10 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 6 :: cgt2_8_3.b11
def b9 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 5 :: cgt2_8_3.b10
def b8 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 4 :: cgt2_8_3.b9
def b7 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 3 :: cgt2_8_3.b8
def b6 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 2 :: cgt2_8_3.b7
def b5 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 1 :: cgt2_8_3.b6
def b4 : List (List Rup.Clause) := inputBlock 8 3 (gt2 (Nat.div 8 2)) 0 :: cgt2_8_3.b5
def b3 : List (List Rup.Clause) := outputShape 3 :: cgt2_8_3.b4
def b2 : List (List Rup.Clause) := hiddenShape 8 2 :: cgt2_8_3.b3
def b1 : List (List Rup.Clause) := hiddenShape 8 1 :: cgt2_8_3.b2
def b0 : List (List Rup.Clause) := hiddenShape 8 0 :: cgt2_8_3.b1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem blocks_flatMap :
    cgt2_8_3.b0.flatMap id = encode 8 3 (gt2 (Nat.div 8 2)) := by
  rw [Net.encode_eq_blockChain]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem origBlocks :
    Rup.scanBlocks cgt2_8_3.tab (cgt2_8_3.db.origs []) cgt2_8_3.b0 = none := by
  rw [
    show cgt2_8_3.b0 = hiddenShape 8 0 :: cgt2_8_3.b1 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep0,
    show cgt2_8_3.b1 = hiddenShape 8 1 :: cgt2_8_3.b2 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep1,
    show cgt2_8_3.b2 = hiddenShape 8 2 :: cgt2_8_3.b3 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep2,
    show cgt2_8_3.b3 = outputShape 3 :: cgt2_8_3.b4 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep3,
    show cgt2_8_3.b4 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 0 :: cgt2_8_3.b5 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep4,
    show cgt2_8_3.b5 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 1 :: cgt2_8_3.b6 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep5,
    show cgt2_8_3.b6 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 2 :: cgt2_8_3.b7 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep6,
    show cgt2_8_3.b7 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 3 :: cgt2_8_3.b8 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep7,
    show cgt2_8_3.b8 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 4 :: cgt2_8_3.b9 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep8,
    show cgt2_8_3.b9 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 5 :: cgt2_8_3.b10 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep9,
    show cgt2_8_3.b10 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 6 :: cgt2_8_3.b11 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep10,
    show cgt2_8_3.b11 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 7 :: cgt2_8_3.b12 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep11,
    show cgt2_8_3.b12 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 8 :: cgt2_8_3.b13 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep12,
    show cgt2_8_3.b13 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 9 :: cgt2_8_3.b14 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep13,
    show cgt2_8_3.b14 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 10 :: cgt2_8_3.b15 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep14,
    show cgt2_8_3.b15 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 11 :: cgt2_8_3.b16 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep15,
    show cgt2_8_3.b16 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 12 :: cgt2_8_3.b17 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep16,
    show cgt2_8_3.b17 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 13 :: cgt2_8_3.b18 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep17,
    show cgt2_8_3.b18 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 14 :: cgt2_8_3.b19 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep18,
    show cgt2_8_3.b19 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 15 :: cgt2_8_3.b20 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep19,
    show cgt2_8_3.b20 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 16 :: cgt2_8_3.b21 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep20,
    show cgt2_8_3.b21 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 17 :: cgt2_8_3.b22 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep21,
    show cgt2_8_3.b22 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 18 :: cgt2_8_3.b23 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep22,
    show cgt2_8_3.b23 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 19 :: cgt2_8_3.b24 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep23,
    show cgt2_8_3.b24 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 20 :: cgt2_8_3.b25 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep24,
    show cgt2_8_3.b25 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 21 :: cgt2_8_3.b26 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep25,
    show cgt2_8_3.b26 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 22 :: cgt2_8_3.b27 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep26,
    show cgt2_8_3.b27 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 23 :: cgt2_8_3.b28 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep27,
    show cgt2_8_3.b28 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 24 :: cgt2_8_3.b29 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep28,
    show cgt2_8_3.b29 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 25 :: cgt2_8_3.b30 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep29,
    show cgt2_8_3.b30 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 26 :: cgt2_8_3.b31 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep30,
    show cgt2_8_3.b31 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 27 :: cgt2_8_3.b32 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep31,
    show cgt2_8_3.b32 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 28 :: cgt2_8_3.b33 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep32,
    show cgt2_8_3.b33 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 29 :: cgt2_8_3.b34 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep33,
    show cgt2_8_3.b34 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 30 :: cgt2_8_3.b35 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep34,
    show cgt2_8_3.b35 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 31 :: cgt2_8_3.b36 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep35,
    show cgt2_8_3.b36 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 32 :: cgt2_8_3.b37 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep36,
    show cgt2_8_3.b37 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 33 :: cgt2_8_3.b38 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep37,
    show cgt2_8_3.b38 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 34 :: cgt2_8_3.b39 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep38,
    show cgt2_8_3.b39 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 35 :: cgt2_8_3.b40 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep39,
    show cgt2_8_3.b40 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 36 :: cgt2_8_3.b41 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep40,
    show cgt2_8_3.b41 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 37 :: cgt2_8_3.b42 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep41,
    show cgt2_8_3.b42 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 38 :: cgt2_8_3.b43 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep42,
    show cgt2_8_3.b43 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 39 :: cgt2_8_3.b44 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep43,
    show cgt2_8_3.b44 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 40 :: cgt2_8_3.b45 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep44,
    show cgt2_8_3.b45 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 41 :: cgt2_8_3.b46 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep45,
    show cgt2_8_3.b46 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 42 :: cgt2_8_3.b47 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep46,
    show cgt2_8_3.b47 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 43 :: cgt2_8_3.b48 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep47,
    show cgt2_8_3.b48 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 44 :: cgt2_8_3.b49 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep48,
    show cgt2_8_3.b49 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 45 :: cgt2_8_3.b50 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep49,
    show cgt2_8_3.b50 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 46 :: cgt2_8_3.b51 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep50,
    show cgt2_8_3.b51 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 47 :: cgt2_8_3.b52 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep51,
    show cgt2_8_3.b52 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 48 :: cgt2_8_3.b53 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep52,
    show cgt2_8_3.b53 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 49 :: cgt2_8_3.b54 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep53,
    show cgt2_8_3.b54 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 50 :: cgt2_8_3.b55 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep54,
    show cgt2_8_3.b55 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 51 :: cgt2_8_3.b56 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep55,
    show cgt2_8_3.b56 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 52 :: cgt2_8_3.b57 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep56,
    show cgt2_8_3.b57 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 53 :: cgt2_8_3.b58 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep57,
    show cgt2_8_3.b58 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 54 :: cgt2_8_3.b59 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep58,
    show cgt2_8_3.b59 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 55 :: cgt2_8_3.b60 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep59,
    show cgt2_8_3.b60 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 56 :: cgt2_8_3.b61 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep60,
    show cgt2_8_3.b61 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 57 :: cgt2_8_3.b62 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep61,
    show cgt2_8_3.b62 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 58 :: cgt2_8_3.b63 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep62,
    show cgt2_8_3.b63 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 59 :: cgt2_8_3.b64 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep63,
    show cgt2_8_3.b64 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 60 :: cgt2_8_3.b65 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep64,
    show cgt2_8_3.b65 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 61 :: cgt2_8_3.b66 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep65,
    show cgt2_8_3.b66 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 62 :: cgt2_8_3.b67 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep66,
    show cgt2_8_3.b67 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 63 :: cgt2_8_3.b68 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep67,
    show cgt2_8_3.b68 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 64 :: cgt2_8_3.b69 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep68,
    show cgt2_8_3.b69 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 65 :: cgt2_8_3.b70 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep69,
    show cgt2_8_3.b70 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 66 :: cgt2_8_3.b71 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep70,
    show cgt2_8_3.b71 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 67 :: cgt2_8_3.b72 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep71,
    show cgt2_8_3.b72 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 68 :: cgt2_8_3.b73 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep72,
    show cgt2_8_3.b73 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 69 :: cgt2_8_3.b74 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep73,
    show cgt2_8_3.b74 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 70 :: cgt2_8_3.b75 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep74,
    show cgt2_8_3.b75 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 71 :: cgt2_8_3.b76 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep75,
    show cgt2_8_3.b76 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 72 :: cgt2_8_3.b77 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep76,
    show cgt2_8_3.b77 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 73 :: cgt2_8_3.b78 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep77,
    show cgt2_8_3.b78 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 74 :: cgt2_8_3.b79 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep78,
    show cgt2_8_3.b79 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 75 :: cgt2_8_3.b80 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep79,
    show cgt2_8_3.b80 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 76 :: cgt2_8_3.b81 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep80,
    show cgt2_8_3.b81 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 77 :: cgt2_8_3.b82 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep81,
    show cgt2_8_3.b82 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 78 :: cgt2_8_3.b83 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep82,
    show cgt2_8_3.b83 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 79 :: cgt2_8_3.b84 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep83,
    show cgt2_8_3.b84 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 80 :: cgt2_8_3.b85 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep84,
    show cgt2_8_3.b85 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 81 :: cgt2_8_3.b86 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep85,
    show cgt2_8_3.b86 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 82 :: cgt2_8_3.b87 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep86,
    show cgt2_8_3.b87 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 83 :: cgt2_8_3.b88 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep87,
    show cgt2_8_3.b88 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 84 :: cgt2_8_3.b89 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep88,
    show cgt2_8_3.b89 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 85 :: cgt2_8_3.b90 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep89,
    show cgt2_8_3.b90 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 86 :: cgt2_8_3.b91 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep90,
    show cgt2_8_3.b91 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 87 :: cgt2_8_3.b92 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep91,
    show cgt2_8_3.b92 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 88 :: cgt2_8_3.b93 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep92,
    show cgt2_8_3.b93 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 89 :: cgt2_8_3.b94 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep93,
    show cgt2_8_3.b94 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 90 :: cgt2_8_3.b95 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep94,
    show cgt2_8_3.b95 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 91 :: cgt2_8_3.b96 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep95,
    show cgt2_8_3.b96 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 92 :: cgt2_8_3.b97 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep96,
    show cgt2_8_3.b97 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 93 :: cgt2_8_3.b98 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep97,
    show cgt2_8_3.b98 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 94 :: cgt2_8_3.b99 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep98,
    show cgt2_8_3.b99 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 95 :: cgt2_8_3.b100 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep99,
    show cgt2_8_3.b100 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 96 :: cgt2_8_3.b101 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep100,
    show cgt2_8_3.b101 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 97 :: cgt2_8_3.b102 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep101,
    show cgt2_8_3.b102 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 98 :: cgt2_8_3.b103 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep102,
    show cgt2_8_3.b103 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 99 :: cgt2_8_3.b104 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep103,
    show cgt2_8_3.b104 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 100 :: cgt2_8_3.b105 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep104,
    show cgt2_8_3.b105 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 101 :: cgt2_8_3.b106 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep105,
    show cgt2_8_3.b106 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 102 :: cgt2_8_3.b107 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep106,
    show cgt2_8_3.b107 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 103 :: cgt2_8_3.b108 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep107,
    show cgt2_8_3.b108 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 104 :: cgt2_8_3.b109 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep108,
    show cgt2_8_3.b109 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 105 :: cgt2_8_3.b110 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep109,
    show cgt2_8_3.b110 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 106 :: cgt2_8_3.b111 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep110,
    show cgt2_8_3.b111 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 107 :: cgt2_8_3.b112 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep111,
    show cgt2_8_3.b112 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 108 :: cgt2_8_3.b113 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep112,
    show cgt2_8_3.b113 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 109 :: cgt2_8_3.b114 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep113,
    show cgt2_8_3.b114 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 110 :: cgt2_8_3.b115 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep114,
    show cgt2_8_3.b115 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 111 :: cgt2_8_3.b116 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep115,
    show cgt2_8_3.b116 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 112 :: cgt2_8_3.b117 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep116,
    show cgt2_8_3.b117 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 113 :: cgt2_8_3.b118 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep117,
    show cgt2_8_3.b118 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 114 :: cgt2_8_3.b119 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep118,
    show cgt2_8_3.b119 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 115 :: cgt2_8_3.b120 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep119,
    show cgt2_8_3.b120 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 116 :: cgt2_8_3.b121 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep120,
    show cgt2_8_3.b121 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 117 :: cgt2_8_3.b122 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep121,
    show cgt2_8_3.b122 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 118 :: cgt2_8_3.b123 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep122,
    show cgt2_8_3.b123 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 119 :: cgt2_8_3.b124 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep123,
    show cgt2_8_3.b124 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 120 :: cgt2_8_3.b125 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep124,
    show cgt2_8_3.b125 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 121 :: cgt2_8_3.b126 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep125,
    show cgt2_8_3.b126 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 122 :: cgt2_8_3.b127 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep126,
    show cgt2_8_3.b127 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 123 :: cgt2_8_3.b128 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep127,
    show cgt2_8_3.b128 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 124 :: cgt2_8_3.b129 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep128,
    show cgt2_8_3.b129 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 125 :: cgt2_8_3.b130 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep129,
    show cgt2_8_3.b130 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 126 :: cgt2_8_3.b131 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep130,
    show cgt2_8_3.b131 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 127 :: cgt2_8_3.b132 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep131,
    show cgt2_8_3.b132 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 128 :: cgt2_8_3.b133 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep132,
    show cgt2_8_3.b133 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 129 :: cgt2_8_3.b134 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep133,
    show cgt2_8_3.b134 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 130 :: cgt2_8_3.b135 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep134,
    show cgt2_8_3.b135 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 131 :: cgt2_8_3.b136 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep135,
    show cgt2_8_3.b136 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 132 :: cgt2_8_3.b137 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep136,
    show cgt2_8_3.b137 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 133 :: cgt2_8_3.b138 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep137,
    show cgt2_8_3.b138 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 134 :: cgt2_8_3.b139 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep138,
    show cgt2_8_3.b139 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 135 :: cgt2_8_3.b140 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep139,
    show cgt2_8_3.b140 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 136 :: cgt2_8_3.b141 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep140,
    show cgt2_8_3.b141 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 137 :: cgt2_8_3.b142 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep141,
    show cgt2_8_3.b142 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 138 :: cgt2_8_3.b143 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep142,
    show cgt2_8_3.b143 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 139 :: cgt2_8_3.b144 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep143,
    show cgt2_8_3.b144 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 140 :: cgt2_8_3.b145 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep144,
    show cgt2_8_3.b145 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 141 :: cgt2_8_3.b146 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep145,
    show cgt2_8_3.b146 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 142 :: cgt2_8_3.b147 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep146,
    show cgt2_8_3.b147 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 143 :: cgt2_8_3.b148 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep147,
    show cgt2_8_3.b148 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 144 :: cgt2_8_3.b149 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep148,
    show cgt2_8_3.b149 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 145 :: cgt2_8_3.b150 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep149,
    show cgt2_8_3.b150 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 146 :: cgt2_8_3.b151 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep150,
    show cgt2_8_3.b151 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 147 :: cgt2_8_3.b152 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep151,
    show cgt2_8_3.b152 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 148 :: cgt2_8_3.b153 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep152,
    show cgt2_8_3.b153 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 149 :: cgt2_8_3.b154 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep153,
    show cgt2_8_3.b154 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 150 :: cgt2_8_3.b155 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep154,
    show cgt2_8_3.b155 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 151 :: cgt2_8_3.b156 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep155,
    show cgt2_8_3.b156 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 152 :: cgt2_8_3.b157 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep156,
    show cgt2_8_3.b157 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 153 :: cgt2_8_3.b158 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep157,
    show cgt2_8_3.b158 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 154 :: cgt2_8_3.b159 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep158,
    show cgt2_8_3.b159 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 155 :: cgt2_8_3.b160 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep159,
    show cgt2_8_3.b160 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 156 :: cgt2_8_3.b161 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep160,
    show cgt2_8_3.b161 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 157 :: cgt2_8_3.b162 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep161,
    show cgt2_8_3.b162 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 158 :: cgt2_8_3.b163 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep162,
    show cgt2_8_3.b163 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 159 :: cgt2_8_3.b164 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep163,
    show cgt2_8_3.b164 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 160 :: cgt2_8_3.b165 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep164,
    show cgt2_8_3.b165 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 161 :: cgt2_8_3.b166 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep165,
    show cgt2_8_3.b166 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 162 :: cgt2_8_3.b167 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep166,
    show cgt2_8_3.b167 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 163 :: cgt2_8_3.b168 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep167,
    show cgt2_8_3.b168 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 164 :: cgt2_8_3.b169 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep168,
    show cgt2_8_3.b169 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 165 :: cgt2_8_3.b170 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep169,
    show cgt2_8_3.b170 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 166 :: cgt2_8_3.b171 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep170,
    show cgt2_8_3.b171 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 167 :: cgt2_8_3.b172 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep171,
    show cgt2_8_3.b172 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 168 :: cgt2_8_3.b173 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep172,
    show cgt2_8_3.b173 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 169 :: cgt2_8_3.b174 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep173,
    show cgt2_8_3.b174 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 170 :: cgt2_8_3.b175 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep174,
    show cgt2_8_3.b175 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 171 :: cgt2_8_3.b176 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep175,
    show cgt2_8_3.b176 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 172 :: cgt2_8_3.b177 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep176,
    show cgt2_8_3.b177 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 173 :: cgt2_8_3.b178 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep177,
    show cgt2_8_3.b178 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 174 :: cgt2_8_3.b179 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep178,
    show cgt2_8_3.b179 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 175 :: cgt2_8_3.b180 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep179,
    show cgt2_8_3.b180 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 176 :: cgt2_8_3.b181 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep180,
    show cgt2_8_3.b181 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 177 :: cgt2_8_3.b182 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep181,
    show cgt2_8_3.b182 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 178 :: cgt2_8_3.b183 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep182,
    show cgt2_8_3.b183 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 179 :: cgt2_8_3.b184 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep183,
    show cgt2_8_3.b184 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 180 :: cgt2_8_3.b185 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep184,
    show cgt2_8_3.b185 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 181 :: cgt2_8_3.b186 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep185,
    show cgt2_8_3.b186 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 182 :: cgt2_8_3.b187 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep186,
    show cgt2_8_3.b187 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 183 :: cgt2_8_3.b188 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep187,
    show cgt2_8_3.b188 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 184 :: cgt2_8_3.b189 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep188,
    show cgt2_8_3.b189 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 185 :: cgt2_8_3.b190 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep189,
    show cgt2_8_3.b190 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 186 :: cgt2_8_3.b191 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep190,
    show cgt2_8_3.b191 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 187 :: cgt2_8_3.b192 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep191,
    show cgt2_8_3.b192 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 188 :: cgt2_8_3.b193 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep192,
    show cgt2_8_3.b193 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 189 :: cgt2_8_3.b194 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep193,
    show cgt2_8_3.b194 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 190 :: cgt2_8_3.b195 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep194,
    show cgt2_8_3.b195 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 191 :: cgt2_8_3.b196 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep195,
    show cgt2_8_3.b196 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 192 :: cgt2_8_3.b197 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep196,
    show cgt2_8_3.b197 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 193 :: cgt2_8_3.b198 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep197,
    show cgt2_8_3.b198 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 194 :: cgt2_8_3.b199 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep198,
    show cgt2_8_3.b199 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 195 :: cgt2_8_3.b200 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep199,
    show cgt2_8_3.b200 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 196 :: cgt2_8_3.b201 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep200,
    show cgt2_8_3.b201 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 197 :: cgt2_8_3.b202 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep201,
    show cgt2_8_3.b202 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 198 :: cgt2_8_3.b203 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep202,
    show cgt2_8_3.b203 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 199 :: cgt2_8_3.b204 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep203,
    show cgt2_8_3.b204 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 200 :: cgt2_8_3.b205 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep204,
    show cgt2_8_3.b205 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 201 :: cgt2_8_3.b206 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep205,
    show cgt2_8_3.b206 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 202 :: cgt2_8_3.b207 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep206,
    show cgt2_8_3.b207 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 203 :: cgt2_8_3.b208 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep207,
    show cgt2_8_3.b208 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 204 :: cgt2_8_3.b209 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep208,
    show cgt2_8_3.b209 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 205 :: cgt2_8_3.b210 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep209,
    show cgt2_8_3.b210 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 206 :: cgt2_8_3.b211 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep210,
    show cgt2_8_3.b211 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 207 :: cgt2_8_3.b212 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep211,
    show cgt2_8_3.b212 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 208 :: cgt2_8_3.b213 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep212,
    show cgt2_8_3.b213 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 209 :: cgt2_8_3.b214 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep213,
    show cgt2_8_3.b214 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 210 :: cgt2_8_3.b215 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep214,
    show cgt2_8_3.b215 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 211 :: cgt2_8_3.b216 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep215,
    show cgt2_8_3.b216 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 212 :: cgt2_8_3.b217 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep216,
    show cgt2_8_3.b217 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 213 :: cgt2_8_3.b218 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep217,
    show cgt2_8_3.b218 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 214 :: cgt2_8_3.b219 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep218,
    show cgt2_8_3.b219 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 215 :: cgt2_8_3.b220 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep219,
    show cgt2_8_3.b220 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 216 :: cgt2_8_3.b221 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep220,
    show cgt2_8_3.b221 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 217 :: cgt2_8_3.b222 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep221,
    show cgt2_8_3.b222 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 218 :: cgt2_8_3.b223 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep222,
    show cgt2_8_3.b223 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 219 :: cgt2_8_3.b224 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep223,
    show cgt2_8_3.b224 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 220 :: cgt2_8_3.b225 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep224,
    show cgt2_8_3.b225 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 221 :: cgt2_8_3.b226 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep225,
    show cgt2_8_3.b226 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 222 :: cgt2_8_3.b227 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep226,
    show cgt2_8_3.b227 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 223 :: cgt2_8_3.b228 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep227,
    show cgt2_8_3.b228 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 224 :: cgt2_8_3.b229 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep228,
    show cgt2_8_3.b229 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 225 :: cgt2_8_3.b230 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep229,
    show cgt2_8_3.b230 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 226 :: cgt2_8_3.b231 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep230,
    show cgt2_8_3.b231 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 227 :: cgt2_8_3.b232 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep231,
    show cgt2_8_3.b232 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 228 :: cgt2_8_3.b233 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep232,
    show cgt2_8_3.b233 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 229 :: cgt2_8_3.b234 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep233,
    show cgt2_8_3.b234 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 230 :: cgt2_8_3.b235 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep234,
    show cgt2_8_3.b235 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 231 :: cgt2_8_3.b236 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep235,
    show cgt2_8_3.b236 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 232 :: cgt2_8_3.b237 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep236,
    show cgt2_8_3.b237 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 233 :: cgt2_8_3.b238 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep237,
    show cgt2_8_3.b238 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 234 :: cgt2_8_3.b239 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep238,
    show cgt2_8_3.b239 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 235 :: cgt2_8_3.b240 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep239,
    show cgt2_8_3.b240 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 236 :: cgt2_8_3.b241 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep240,
    show cgt2_8_3.b241 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 237 :: cgt2_8_3.b242 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep241,
    show cgt2_8_3.b242 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 238 :: cgt2_8_3.b243 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep242,
    show cgt2_8_3.b243 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 239 :: cgt2_8_3.b244 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep243,
    show cgt2_8_3.b244 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 240 :: cgt2_8_3.b245 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep244,
    show cgt2_8_3.b245 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 241 :: cgt2_8_3.b246 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep245,
    show cgt2_8_3.b246 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 242 :: cgt2_8_3.b247 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep246,
    show cgt2_8_3.b247 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 243 :: cgt2_8_3.b248 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep247,
    show cgt2_8_3.b248 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 244 :: cgt2_8_3.b249 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep248,
    show cgt2_8_3.b249 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 245 :: cgt2_8_3.b250 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep249,
    show cgt2_8_3.b250 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 246 :: cgt2_8_3.b251 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep250,
    show cgt2_8_3.b251 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 247 :: cgt2_8_3.b252 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep251,
    show cgt2_8_3.b252 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 248 :: cgt2_8_3.b253 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep252,
    show cgt2_8_3.b253 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 249 :: cgt2_8_3.b254 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep253,
    show cgt2_8_3.b254 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 250 :: cgt2_8_3.b255 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep254,
    show cgt2_8_3.b255 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 251 :: cgt2_8_3.b256 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep255,
    show cgt2_8_3.b256 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 252 :: cgt2_8_3.b257 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep256,
    show cgt2_8_3.b257 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 253 :: cgt2_8_3.b258 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep257,
    show cgt2_8_3.b258 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 254 :: cgt2_8_3.b259 from rfl,
    Rup.scanBlocks_step cgt2_8_3.origStep258,
    show cgt2_8_3.b259 = inputBlock 8 3 (gt2 (Nat.div 8 2)) 255 :: cgt2_8_3.b260 from rfl,
    Rup.scanBlocks_none cgt2_8_3.origStep259]

theorem orig : Rup.subseq cgt2_8_3.tab (cgt2_8_3.db.origs [])
    (encode 8 3 (gt2 (Nat.div 8 2))) = true :=
  Rup.subseq_of_scanBlocks blocks_flatMap origBlocks

end cgt2_8_3
end Net
