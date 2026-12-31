import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows02048_02080 : List CellEndpoint := [
  ⟨4075340,4324317⟩,
  ⟨4075113,4324102⟩,
  ⟨4074886,4323886⟩,
  ⟨4074659,4323671⟩,
  ⟨4074432,4323456⟩,
  ⟨4074205,4323242⟩,
  ⟨4073979,4323027⟩,
  ⟨4073752,4322812⟩,
  ⟨4073526,4322597⟩,
  ⟨4073300,4322383⟩,
  ⟨4073073,4322169⟩,
  ⟨4072847,4321954⟩,
  ⟨4072621,4321740⟩,
  ⟨4072395,4321526⟩,
  ⟨4072170,4321312⟩,
  ⟨4071944,4321098⟩,
  ⟨4071718,4320884⟩,
  ⟨4071493,4320670⟩,
  ⟨4071267,4320457⟩,
  ⟨4071042,4320243⟩,
  ⟨4070817,4320030⟩,
  ⟨4070592,4319816⟩,
  ⟨4070367,4319603⟩,
  ⟨4070142,4319390⟩,
  ⟨4069917,4319177⟩,
  ⟨4069692,4318964⟩,
  ⟨4069468,4318751⟩,
  ⟨4069243,4318538⟩,
  ⟨4069019,4318325⟩,
  ⟨4068794,4318113⟩,
  ⟨4068570,4317900⟩,
  ⟨4068346,4317688⟩
]

theorem screenExample100000Block02048_02080 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02048 screenExample100000Boundary02080 screenExample100000Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2048 screenExample100000Rows02048_02080 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02080_02112 : List CellEndpoint := [
  ⟨4068122,4317475⟩,
  ⟨4067898,4317263⟩,
  ⟨4067674,4317051⟩,
  ⟨4067450,4316839⟩,
  ⟨4067227,4316627⟩,
  ⟨4067003,4316415⟩,
  ⟨4066780,4316203⟩,
  ⟨4066556,4315992⟩,
  ⟨4066333,4315780⟩,
  ⟨4066110,4315568⟩,
  ⟨4065887,4315357⟩,
  ⟨4065664,4315146⟩,
  ⟨4065441,4314934⟩,
  ⟨4065218,4314723⟩,
  ⟨4064995,4314512⟩,
  ⟨4064773,4314301⟩,
  ⟨4064550,4314090⟩,
  ⟨4064328,4313880⟩,
  ⟨4064106,4313669⟩,
  ⟨4063883,4313458⟩,
  ⟨4063661,4313248⟩,
  ⟨4063439,4313037⟩,
  ⟨4063217,4312827⟩,
  ⟨4062995,4312617⟩,
  ⟨4062774,4312407⟩,
  ⟨4062552,4312197⟩,
  ⟨4062330,4311987⟩,
  ⟨4062109,4311777⟩,
  ⟨4061888,4311567⟩,
  ⟨4061666,4311357⟩,
  ⟨4061445,4311148⟩,
  ⟨4061224,4310938⟩
]

theorem screenExample100000Block02080_02112 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02080 screenExample100000Boundary02112 screenExample100000Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2080 screenExample100000Rows02080_02112 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02112_02144 : List CellEndpoint := [
  ⟨4061003,4310729⟩,
  ⟨4060782,4310519⟩,
  ⟨4060561,4310310⟩,
  ⟨4060341,4310101⟩,
  ⟨4060120,4309892⟩,
  ⟨4059899,4309683⟩,
  ⟨4059679,4309474⟩,
  ⟨4059459,4309265⟩,
  ⟨4059238,4309056⟩,
  ⟨4059018,4308848⟩,
  ⟨4058798,4308639⟩,
  ⟨4058578,4308431⟩,
  ⟨4058358,4308222⟩,
  ⟨4058138,4308014⟩,
  ⟨4057919,4307806⟩,
  ⟨4057699,4307598⟩,
  ⟨4057480,4307390⟩,
  ⟨4057260,4307182⟩,
  ⟨4057041,4306974⟩,
  ⟨4056822,4306766⟩,
  ⟨4056603,4306559⟩,
  ⟨4056383,4306351⟩,
  ⟨4056165,4306144⟩,
  ⟨4055946,4305936⟩,
  ⟨4055727,4305729⟩,
  ⟨4055508,4305522⟩,
  ⟨4055290,4305315⟩,
  ⟨4055071,4305108⟩,
  ⟨4054853,4304901⟩,
  ⟨4054634,4304694⟩,
  ⟨4054416,4304487⟩,
  ⟨4054198,4304281⟩
]

theorem screenExample100000Block02112_02144 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02112 screenExample100000Boundary02144 screenExample100000Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2112 screenExample100000Rows02112_02144 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02144_02176 : List CellEndpoint := [
  ⟨4053980,4304074⟩,
  ⟨4053762,4303867⟩,
  ⟨4053544,4303661⟩,
  ⟨4053326,4303455⟩,
  ⟨4053109,4303248⟩,
  ⟨4052891,4303042⟩,
  ⟨4052674,4302836⟩,
  ⟨4052456,4302630⟩,
  ⟨4052239,4302424⟩,
  ⟨4052022,4302219⟩,
  ⟨4051805,4302013⟩,
  ⟨4051587,4301807⟩,
  ⟨4051370,4301602⟩,
  ⟨4051154,4301396⟩,
  ⟨4050937,4301191⟩,
  ⟨4050720,4300985⟩,
  ⟨4050504,4300780⟩,
  ⟨4050287,4300575⟩,
  ⟨4050071,4300370⟩,
  ⟨4049854,4300165⟩,
  ⟨4049638,4299960⟩,
  ⟨4049422,4299756⟩,
  ⟨4049206,4299551⟩,
  ⟨4048990,4299346⟩,
  ⟨4048774,4299142⟩,
  ⟨4048558,4298937⟩,
  ⟨4048343,4298733⟩,
  ⟨4048127,4298529⟩,
  ⟨4047911,4298324⟩,
  ⟨4047696,4298120⟩,
  ⟨4047481,4297916⟩,
  ⟨4047265,4297712⟩
]

theorem screenExample100000Block02144_02176 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02144 screenExample100000Boundary02176 screenExample100000Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2144 screenExample100000Rows02144_02176 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02176_02208 : List CellEndpoint := [
  ⟨4047050,4297509⟩,
  ⟨4046835,4297305⟩,
  ⟨4046620,4297101⟩,
  ⟨4046405,4296898⟩,
  ⟨4046190,4296694⟩,
  ⟨4045976,4296491⟩,
  ⟨4045761,4296287⟩,
  ⟨4045546,4296084⟩,
  ⟨4045332,4295881⟩,
  ⟨4045118,4295678⟩,
  ⟨4044903,4295475⟩,
  ⟨4044689,4295272⟩,
  ⟨4044475,4295069⟩,
  ⟨4044261,4294866⟩,
  ⟨4044047,4294664⟩,
  ⟨4043833,4294461⟩,
  ⟨4043619,4294259⟩,
  ⟨4043406,4294056⟩,
  ⟨4043192,4293854⟩,
  ⟨4042979,4293652⟩,
  ⟨4042765,4293450⟩,
  ⟨4042552,4293247⟩,
  ⟨4042339,4293045⟩,
  ⟨4042125,4292844⟩,
  ⟨4041912,4292642⟩,
  ⟨4041699,4292440⟩,
  ⟨4041487,4292238⟩,
  ⟨4041274,4292037⟩,
  ⟨4041061,4291835⟩,
  ⟨4040848,4291634⟩,
  ⟨4040636,4291433⟩,
  ⟨4040423,4291231⟩
]

theorem screenExample100000Block02176_02208 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02176 screenExample100000Boundary02208 screenExample100000Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2176 screenExample100000Rows02176_02208 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02208_02240 : List CellEndpoint := [
  ⟨4040211,4291030⟩,
  ⟨4039999,4290829⟩,
  ⟨4039786,4290628⟩,
  ⟨4039574,4290427⟩,
  ⟨4039362,4290226⟩,
  ⟨4039150,4290026⟩,
  ⟨4038938,4289825⟩,
  ⟨4038727,4289624⟩,
  ⟨4038515,4289424⟩,
  ⟨4038303,4289223⟩,
  ⟨4038092,4289023⟩,
  ⟨4037880,4288823⟩,
  ⟨4037669,4288623⟩,
  ⟨4037458,4288423⟩,
  ⟨4037247,4288223⟩,
  ⟨4037036,4288023⟩,
  ⟨4036825,4287823⟩,
  ⟨4036614,4287623⟩,
  ⟨4036403,4287423⟩,
  ⟨4036192,4287224⟩,
  ⟨4035981,4287024⟩,
  ⟨4035771,4286825⟩,
  ⟨4035560,4286625⟩,
  ⟨4035350,4286426⟩,
  ⟨4035140,4286227⟩,
  ⟨4034929,4286028⟩,
  ⟨4034719,4285829⟩,
  ⟨4034509,4285630⟩,
  ⟨4034299,4285431⟩,
  ⟨4034089,4285232⟩,
  ⟨4033879,4285033⟩,
  ⟨4033670,4284835⟩
]

theorem screenExample100000Block02208_02240 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02208 screenExample100000Boundary02240 screenExample100000Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2208 screenExample100000Rows02208_02240 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02240_02272 : List CellEndpoint := [
  ⟨4033460,4284636⟩,
  ⟨4033250,4284438⟩,
  ⟨4033041,4284239⟩,
  ⟨4032831,4284041⟩,
  ⟨4032622,4283843⟩,
  ⟨4032413,4283645⟩,
  ⟨4032204,4283446⟩,
  ⟨4031995,4283248⟩,
  ⟨4031786,4283051⟩,
  ⟨4031577,4282853⟩,
  ⟨4031368,4282655⟩,
  ⟨4031159,4282457⟩,
  ⟨4030950,4282260⟩,
  ⟨4030742,4282062⟩,
  ⟨4030533,4281865⟩,
  ⟨4030325,4281667⟩,
  ⟨4030117,4281470⟩,
  ⟨4029908,4281273⟩,
  ⟨4029700,4281076⟩,
  ⟨4029492,4280879⟩,
  ⟨4029284,4280682⟩,
  ⟨4029076,4280485⟩,
  ⟨4028868,4280288⟩,
  ⟨4028661,4280091⟩,
  ⟨4028453,4279895⟩,
  ⟨4028245,4279698⟩,
  ⟨4028038,4279502⟩,
  ⟨4027830,4279305⟩,
  ⟨4027623,4279109⟩,
  ⟨4027416,4278913⟩,
  ⟨4027209,4278716⟩,
  ⟨4027002,4278520⟩
]

theorem screenExample100000Block02240_02272 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02240 screenExample100000Boundary02272 screenExample100000Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2240 screenExample100000Rows02240_02272 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02272_02304 : List CellEndpoint := [
  ⟨4026795,4278324⟩,
  ⟨4026588,4278128⟩,
  ⟨4026381,4277933⟩,
  ⟨4026174,4277737⟩,
  ⟨4025967,4277541⟩,
  ⟨4025761,4277345⟩,
  ⟨4025554,4277150⟩,
  ⟨4025348,4276954⟩,
  ⟨4025141,4276759⟩,
  ⟨4024935,4276564⟩,
  ⟨4024729,4276368⟩,
  ⟨4024523,4276173⟩,
  ⟨4024317,4275978⟩,
  ⟨4024111,4275783⟩,
  ⟨4023905,4275588⟩,
  ⟨4023699,4275393⟩,
  ⟨4023493,4275199⟩,
  ⟨4023288,4275004⟩,
  ⟨4023082,4274809⟩,
  ⟨4022877,4274615⟩,
  ⟨4022671,4274420⟩,
  ⟨4022466,4274226⟩,
  ⟨4022261,4274031⟩,
  ⟨4022055,4273837⟩,
  ⟨4021850,4273643⟩,
  ⟨4021645,4273449⟩,
  ⟨4021440,4273255⟩,
  ⟨4021236,4273061⟩,
  ⟨4021031,4272867⟩,
  ⟨4020826,4272673⟩,
  ⟨4020622,4272480⟩,
  ⟨4020417,4272286⟩
]

theorem screenExample100000Block02272_02304 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02272 screenExample100000Boundary02304 screenExample100000Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2272 screenExample100000Rows02272_02304 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02048_02112 : List CellEndpoint := screenExample100000Rows02048_02080++screenExample100000Rows02080_02112
theorem screenExample100000Block02048_02112 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02048 screenExample100000Boundary02112 screenExample100000Rows02048_02112 :=
  screenExample100000Block02048_02080.append screenExample100000Block02080_02112

def screenExample100000Rows02112_02176 : List CellEndpoint := screenExample100000Rows02112_02144++screenExample100000Rows02144_02176
theorem screenExample100000Block02112_02176 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02112 screenExample100000Boundary02176 screenExample100000Rows02112_02176 :=
  screenExample100000Block02112_02144.append screenExample100000Block02144_02176

def screenExample100000Rows02048_02176 : List CellEndpoint := screenExample100000Rows02048_02112++screenExample100000Rows02112_02176
theorem screenExample100000Block02048_02176 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02048 screenExample100000Boundary02176 screenExample100000Rows02048_02176 :=
  screenExample100000Block02048_02112.append screenExample100000Block02112_02176

def screenExample100000Rows02176_02240 : List CellEndpoint := screenExample100000Rows02176_02208++screenExample100000Rows02208_02240
theorem screenExample100000Block02176_02240 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02176 screenExample100000Boundary02240 screenExample100000Rows02176_02240 :=
  screenExample100000Block02176_02208.append screenExample100000Block02208_02240

def screenExample100000Rows02240_02304 : List CellEndpoint := screenExample100000Rows02240_02272++screenExample100000Rows02272_02304
theorem screenExample100000Block02240_02304 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02240 screenExample100000Boundary02304 screenExample100000Rows02240_02304 :=
  screenExample100000Block02240_02272.append screenExample100000Block02272_02304

def screenExample100000Rows02176_02304 : List CellEndpoint := screenExample100000Rows02176_02240++screenExample100000Rows02240_02304
theorem screenExample100000Block02176_02304 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02176 screenExample100000Boundary02304 screenExample100000Rows02176_02304 :=
  screenExample100000Block02176_02240.append screenExample100000Block02240_02304

def screenExample100000Rows02048_02304 : List CellEndpoint := screenExample100000Rows02048_02176++screenExample100000Rows02176_02304
theorem screenExample100000Block02048_02304 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02048 screenExample100000Boundary02304 screenExample100000Rows02048_02304 :=
  screenExample100000Block02048_02176.append screenExample100000Block02176_02304

end V8.RealModel.ScreenGrid
