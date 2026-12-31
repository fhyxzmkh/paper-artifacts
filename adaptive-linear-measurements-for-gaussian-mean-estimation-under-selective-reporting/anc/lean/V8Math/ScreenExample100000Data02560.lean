import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows02560_02592 : List CellEndpoint := [
  ⟨3970312,4224878⟩,
  ⟨3970126,4224702⟩,
  ⟨3969940,4224526⟩,
  ⟨3969754,4224350⟩,
  ⟨3969568,4224174⟩,
  ⟨3969382,4223999⟩,
  ⟨3969197,4223823⟩,
  ⟨3969011,4223648⟩,
  ⟨3968826,4223472⟩,
  ⟨3968640,4223297⟩,
  ⟨3968455,4223121⟩,
  ⟨3968269,4222946⟩,
  ⟨3968084,4222771⟩,
  ⟨3967899,4222596⟩,
  ⟨3967713,4222420⟩,
  ⟨3967528,4222245⟩,
  ⟨3967343,4222070⟩,
  ⟨3967158,4221896⟩,
  ⟨3966973,4221721⟩,
  ⟨3966788,4221546⟩,
  ⟨3966604,4221371⟩,
  ⟨3966419,4221196⟩,
  ⟨3966234,4221022⟩,
  ⟨3966050,4220847⟩,
  ⟨3965865,4220673⟩,
  ⟨3965681,4220498⟩,
  ⟨3965496,4220324⟩,
  ⟨3965312,4220150⟩,
  ⟨3965127,4219975⟩,
  ⟨3964943,4219801⟩,
  ⟨3964759,4219627⟩,
  ⟨3964575,4219453⟩
]

theorem screenExample100000Block02560_02592 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02560 screenExample100000Boundary02592 screenExample100000Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2560 screenExample100000Rows02560_02592 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02592_02624 : List CellEndpoint := [
  ⟨3964391,4219279⟩,
  ⟨3964207,4219105⟩,
  ⟨3964023,4218931⟩,
  ⟨3963839,4218757⟩,
  ⟨3963655,4218584⟩,
  ⟨3963472,4218410⟩,
  ⟨3963288,4218236⟩,
  ⟨3963104,4218063⟩,
  ⟨3962921,4217889⟩,
  ⟨3962737,4217716⟩,
  ⟨3962554,4217542⟩,
  ⟨3962371,4217369⟩,
  ⟨3962187,4217196⟩,
  ⟨3962004,4217022⟩,
  ⟨3961821,4216849⟩,
  ⟨3961638,4216676⟩,
  ⟨3961455,4216503⟩,
  ⟨3961272,4216330⟩,
  ⟨3961089,4216157⟩,
  ⟨3960906,4215984⟩,
  ⟨3960723,4215811⟩,
  ⟨3960541,4215639⟩,
  ⟨3960358,4215466⟩,
  ⟨3960175,4215293⟩,
  ⟨3959993,4215121⟩,
  ⟨3959810,4214948⟩,
  ⟨3959628,4214776⟩,
  ⟨3959446,4214604⟩,
  ⟨3959263,4214431⟩,
  ⟨3959081,4214259⟩,
  ⟨3958899,4214087⟩,
  ⟨3958717,4213915⟩
]

theorem screenExample100000Block02592_02624 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02592 screenExample100000Boundary02624 screenExample100000Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2592 screenExample100000Rows02592_02624 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02624_02656 : List CellEndpoint := [
  ⟨3958535,4213742⟩,
  ⟨3958353,4213570⟩,
  ⟨3958171,4213398⟩,
  ⟨3957989,4213227⟩,
  ⟨3957807,4213055⟩,
  ⟨3957625,4212883⟩,
  ⟨3957444,4212711⟩,
  ⟨3957262,4212539⟩,
  ⟨3957081,4212368⟩,
  ⟨3956899,4212196⟩,
  ⟨3956718,4212025⟩,
  ⟨3956536,4211853⟩,
  ⟨3956355,4211682⟩,
  ⟨3956174,4211511⟩,
  ⟨3955993,4211339⟩,
  ⟨3955811,4211168⟩,
  ⟨3955630,4210997⟩,
  ⟨3955449,4210826⟩,
  ⟨3955268,4210655⟩,
  ⟨3955088,4210484⟩,
  ⟨3954907,4210313⟩,
  ⟨3954726,4210142⟩,
  ⟨3954545,4209971⟩,
  ⟨3954365,4209801⟩,
  ⟨3954184,4209630⟩,
  ⟨3954004,4209459⟩,
  ⟨3953823,4209289⟩,
  ⟨3953643,4209118⟩,
  ⟨3953462,4208948⟩,
  ⟨3953282,4208777⟩,
  ⟨3953102,4208607⟩,
  ⟨3952922,4208437⟩
]

theorem screenExample100000Block02624_02656 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02624 screenExample100000Boundary02656 screenExample100000Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2624 screenExample100000Rows02624_02656 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02656_02688 : List CellEndpoint := [
  ⟨3952742,4208267⟩,
  ⟨3952562,4208096⟩,
  ⟨3952382,4207926⟩,
  ⟨3952202,4207756⟩,
  ⟨3952022,4207586⟩,
  ⟨3951842,4207416⟩,
  ⟨3951663,4207246⟩,
  ⟨3951483,4207077⟩,
  ⟨3951303,4206907⟩,
  ⟨3951124,4206737⟩,
  ⟨3950944,4206568⟩,
  ⟨3950765,4206398⟩,
  ⟨3950585,4206228⟩,
  ⟨3950406,4206059⟩,
  ⟨3950227,4205890⟩,
  ⟨3950048,4205720⟩,
  ⟨3949869,4205551⟩,
  ⟨3949690,4205382⟩,
  ⟨3949511,4205212⟩,
  ⟨3949332,4205043⟩,
  ⟨3949153,4204874⟩,
  ⟨3948974,4204705⟩,
  ⟨3948795,4204536⟩,
  ⟨3948616,4204367⟩,
  ⟨3948438,4204199⟩,
  ⟨3948259,4204030⟩,
  ⟨3948081,4203861⟩,
  ⟨3947902,4203692⟩,
  ⟨3947724,4203524⟩,
  ⟨3947545,4203355⟩,
  ⟨3947367,4203187⟩,
  ⟨3947189,4203018⟩
]

theorem screenExample100000Block02656_02688 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02656 screenExample100000Boundary02688 screenExample100000Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2656 screenExample100000Rows02656_02688 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02688_02720 : List CellEndpoint := [
  ⟨3947011,4202850⟩,
  ⟨3946833,4202681⟩,
  ⟨3946654,4202513⟩,
  ⟨3946476,4202345⟩,
  ⟨3946299,4202177⟩,
  ⟨3946121,4202009⟩,
  ⟨3945943,4201841⟩,
  ⟨3945765,4201673⟩,
  ⟨3945587,4201505⟩,
  ⟨3945410,4201337⟩,
  ⟨3945232,4201169⟩,
  ⟨3945055,4201001⟩,
  ⟨3944877,4200834⟩,
  ⟨3944700,4200666⟩,
  ⟨3944522,4200498⟩,
  ⟨3944345,4200331⟩,
  ⟨3944168,4200163⟩,
  ⟨3943991,4199996⟩,
  ⟨3943814,4199828⟩,
  ⟨3943637,4199661⟩,
  ⟨3943459,4199494⟩,
  ⟨3943283,4199327⟩,
  ⟨3943106,4199159⟩,
  ⟨3942929,4198992⟩,
  ⟨3942752,4198825⟩,
  ⟨3942575,4198658⟩,
  ⟨3942399,4198491⟩,
  ⟨3942222,4198325⟩,
  ⟨3942046,4198158⟩,
  ⟨3941869,4197991⟩,
  ⟨3941693,4197824⟩,
  ⟨3941516,4197658⟩
]

theorem screenExample100000Block02688_02720 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02688 screenExample100000Boundary02720 screenExample100000Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2688 screenExample100000Rows02688_02720 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02720_02752 : List CellEndpoint := [
  ⟨3941340,4197491⟩,
  ⟨3941164,4197324⟩,
  ⟨3940988,4197158⟩,
  ⟨3940811,4196991⟩,
  ⟨3940635,4196825⟩,
  ⟨3940459,4196659⟩,
  ⟨3940283,4196493⟩,
  ⟨3940107,4196326⟩,
  ⟨3939932,4196160⟩,
  ⟨3939756,4195994⟩,
  ⟨3939580,4195828⟩,
  ⟨3939404,4195662⟩,
  ⟨3939229,4195496⟩,
  ⟨3939053,4195330⟩,
  ⟨3938878,4195164⟩,
  ⟨3938702,4194999⟩,
  ⟨3938527,4194833⟩,
  ⟨3938352,4194667⟩,
  ⟨3938176,4194502⟩,
  ⟨3938001,4194336⟩,
  ⟨3937826,4194170⟩,
  ⟨3937651,4194005⟩,
  ⟨3937476,4193840⟩,
  ⟨3937301,4193674⟩,
  ⟨3937126,4193509⟩,
  ⟨3936951,4193344⟩,
  ⟨3936776,4193179⟩,
  ⟨3936601,4193013⟩,
  ⟨3936427,4192848⟩,
  ⟨3936252,4192683⟩,
  ⟨3936077,4192518⟩,
  ⟨3935903,4192354⟩
]

theorem screenExample100000Block02720_02752 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02720 screenExample100000Boundary02752 screenExample100000Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2720 screenExample100000Rows02720_02752 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02752_02784 : List CellEndpoint := [
  ⟨3935728,4192189⟩,
  ⟨3935554,4192024⟩,
  ⟨3935380,4191859⟩,
  ⟨3935205,4191694⟩,
  ⟨3935031,4191530⟩,
  ⟨3934857,4191365⟩,
  ⟨3934683,4191201⟩,
  ⟨3934509,4191036⟩,
  ⟨3934335,4190872⟩,
  ⟨3934161,4190707⟩,
  ⟨3933987,4190543⟩,
  ⟨3933813,4190379⟩,
  ⟨3933639,4190215⟩,
  ⟨3933465,4190050⟩,
  ⟨3933292,4189886⟩,
  ⟨3933118,4189722⟩,
  ⟨3932944,4189558⟩,
  ⟨3932771,4189394⟩,
  ⟨3932597,4189230⟩,
  ⟨3932424,4189067⟩,
  ⟨3932251,4188903⟩,
  ⟨3932077,4188739⟩,
  ⟨3931904,4188575⟩,
  ⟨3931731,4188412⟩,
  ⟨3931558,4188248⟩,
  ⟨3931385,4188085⟩,
  ⟨3931212,4187921⟩,
  ⟨3931039,4187758⟩,
  ⟨3930866,4187595⟩,
  ⟨3930693,4187431⟩,
  ⟨3930520,4187268⟩,
  ⟨3930347,4187105⟩
]

theorem screenExample100000Block02752_02784 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02752 screenExample100000Boundary02784 screenExample100000Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2752 screenExample100000Rows02752_02784 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02784_02816 : List CellEndpoint := [
  ⟨3930175,4186942⟩,
  ⟨3930002,4186779⟩,
  ⟨3929829,4186616⟩,
  ⟨3929657,4186453⟩,
  ⟨3929484,4186290⟩,
  ⟨3929312,4186127⟩,
  ⟨3929140,4185964⟩,
  ⟨3928967,4185801⟩,
  ⟨3928795,4185638⟩,
  ⟨3928623,4185476⟩,
  ⟨3928451,4185313⟩,
  ⟨3928279,4185151⟩,
  ⟨3928106,4184988⟩,
  ⟨3927934,4184826⟩,
  ⟨3927763,4184663⟩,
  ⟨3927591,4184501⟩,
  ⟨3927419,4184339⟩,
  ⟨3927247,4184176⟩,
  ⟨3927075,4184014⟩,
  ⟨3926904,4183852⟩,
  ⟨3926732,4183690⟩,
  ⟨3926561,4183528⟩,
  ⟨3926389,4183366⟩,
  ⟨3926218,4183204⟩,
  ⟨3926046,4183042⟩,
  ⟨3925875,4182880⟩,
  ⟨3925704,4182718⟩,
  ⟨3925532,4182557⟩,
  ⟨3925361,4182395⟩,
  ⟨3925190,4182233⟩,
  ⟨3925019,4182072⟩,
  ⟨3924848,4181910⟩
]

theorem screenExample100000Block02784_02816 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02784 screenExample100000Boundary02816 screenExample100000Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2784 screenExample100000Rows02784_02816 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02560_02624 : List CellEndpoint := screenExample100000Rows02560_02592++screenExample100000Rows02592_02624
theorem screenExample100000Block02560_02624 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02560 screenExample100000Boundary02624 screenExample100000Rows02560_02624 :=
  screenExample100000Block02560_02592.append screenExample100000Block02592_02624

def screenExample100000Rows02624_02688 : List CellEndpoint := screenExample100000Rows02624_02656++screenExample100000Rows02656_02688
theorem screenExample100000Block02624_02688 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02624 screenExample100000Boundary02688 screenExample100000Rows02624_02688 :=
  screenExample100000Block02624_02656.append screenExample100000Block02656_02688

def screenExample100000Rows02560_02688 : List CellEndpoint := screenExample100000Rows02560_02624++screenExample100000Rows02624_02688
theorem screenExample100000Block02560_02688 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02560 screenExample100000Boundary02688 screenExample100000Rows02560_02688 :=
  screenExample100000Block02560_02624.append screenExample100000Block02624_02688

def screenExample100000Rows02688_02752 : List CellEndpoint := screenExample100000Rows02688_02720++screenExample100000Rows02720_02752
theorem screenExample100000Block02688_02752 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02688 screenExample100000Boundary02752 screenExample100000Rows02688_02752 :=
  screenExample100000Block02688_02720.append screenExample100000Block02720_02752

def screenExample100000Rows02752_02816 : List CellEndpoint := screenExample100000Rows02752_02784++screenExample100000Rows02784_02816
theorem screenExample100000Block02752_02816 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02752 screenExample100000Boundary02816 screenExample100000Rows02752_02816 :=
  screenExample100000Block02752_02784.append screenExample100000Block02784_02816

def screenExample100000Rows02688_02816 : List CellEndpoint := screenExample100000Rows02688_02752++screenExample100000Rows02752_02816
theorem screenExample100000Block02688_02816 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02688 screenExample100000Boundary02816 screenExample100000Rows02688_02816 :=
  screenExample100000Block02688_02752.append screenExample100000Block02752_02816

def screenExample100000Rows02560_02816 : List CellEndpoint := screenExample100000Rows02560_02688++screenExample100000Rows02688_02816
theorem screenExample100000Block02560_02816 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02560 screenExample100000Boundary02816 screenExample100000Rows02560_02816 :=
  screenExample100000Block02560_02688.append screenExample100000Block02688_02816

end V8.RealModel.ScreenGrid
