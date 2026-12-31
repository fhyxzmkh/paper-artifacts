import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows06144_06176 : List CellEndpoint := [
  ⟨4001052,4253871⟩,
  ⟨4000975,4253798⟩,
  ⟨4000898,4253726⟩,
  ⟨4000821,4253653⟩,
  ⟨4000744,4253580⟩,
  ⟨4000667,4253507⟩,
  ⟨4000590,4253434⟩,
  ⟨4000513,4253362⟩,
  ⟨4000436,4253289⟩,
  ⟨4000359,4253216⟩,
  ⟨4000282,4253143⟩,
  ⟨4000205,4253070⟩,
  ⟨4000128,4252998⟩,
  ⟨4000052,4252925⟩,
  ⟨3999975,4252852⟩,
  ⟨3999898,4252780⟩,
  ⟨3999821,4252707⟩,
  ⟨3999744,4252634⟩,
  ⟨3999667,4252562⟩,
  ⟨3999590,4252489⟩,
  ⟨3999513,4252416⟩,
  ⟨3999437,4252344⟩,
  ⟨3999360,4252271⟩,
  ⟨3999283,4252198⟩,
  ⟨3999206,4252126⟩,
  ⟨3999129,4252053⟩,
  ⟨3999053,4251981⟩,
  ⟨3998976,4251908⟩,
  ⟨3998899,4251836⟩,
  ⟨3998822,4251763⟩,
  ⟨3998746,4251690⟩,
  ⟨3998669,4251618⟩
]

theorem screenB592400Block06144_06176 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06144 screenB592400Boundary06176 screenB592400Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6144 screenB592400Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06176_06208 : List CellEndpoint := [
  ⟨3998592,4251545⟩,
  ⟨3998516,4251473⟩,
  ⟨3998439,4251400⟩,
  ⟨3998362,4251328⟩,
  ⟨3998286,4251255⟩,
  ⟨3998209,4251183⟩,
  ⟨3998132,4251111⟩,
  ⟨3998056,4251038⟩,
  ⟨3997979,4250966⟩,
  ⟨3997902,4250893⟩,
  ⟨3997826,4250821⟩,
  ⟨3997749,4250748⟩,
  ⟨3997673,4250676⟩,
  ⟨3997596,4250604⟩,
  ⟨3997520,4250531⟩,
  ⟨3997443,4250459⟩,
  ⟨3997367,4250387⟩,
  ⟨3997290,4250314⟩,
  ⟨3997214,4250242⟩,
  ⟨3997137,4250170⟩,
  ⟨3997061,4250097⟩,
  ⟨3996984,4250025⟩,
  ⟨3996908,4249953⟩,
  ⟨3996831,4249880⟩,
  ⟨3996755,4249808⟩,
  ⟨3996678,4249736⟩,
  ⟨3996602,4249664⟩,
  ⟨3996525,4249591⟩,
  ⟨3996449,4249519⟩,
  ⟨3996373,4249447⟩,
  ⟨3996296,4249375⟩,
  ⟨3996220,4249303⟩
]

theorem screenB592400Block06176_06208 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06176 screenB592400Boundary06208 screenB592400Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6176 screenB592400Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06208_06240 : List CellEndpoint := [
  ⟨3996144,4249230⟩,
  ⟨3996067,4249158⟩,
  ⟨3995991,4249086⟩,
  ⟨3995915,4249014⟩,
  ⟨3995838,4248942⟩,
  ⟨3995762,4248870⟩,
  ⟨3995686,4248798⟩,
  ⟨3995609,4248725⟩,
  ⟨3995533,4248653⟩,
  ⟨3995457,4248581⟩,
  ⟨3995381,4248509⟩,
  ⟨3995304,4248437⟩,
  ⟨3995228,4248365⟩,
  ⟨3995152,4248293⟩,
  ⟨3995076,4248221⟩,
  ⟨3995000,4248149⟩,
  ⟨3994924,4248077⟩,
  ⟨3994847,4248005⟩,
  ⟨3994771,4247933⟩,
  ⟨3994695,4247861⟩,
  ⟨3994619,4247789⟩,
  ⟨3994543,4247717⟩,
  ⟨3994467,4247645⟩,
  ⟨3994391,4247573⟩,
  ⟨3994314,4247501⟩,
  ⟨3994238,4247429⟩,
  ⟨3994162,4247357⟩,
  ⟨3994086,4247286⟩,
  ⟨3994010,4247214⟩,
  ⟨3993934,4247142⟩,
  ⟨3993858,4247070⟩,
  ⟨3993782,4246998⟩
]

theorem screenB592400Block06208_06240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06208 screenB592400Boundary06240 screenB592400Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6208 screenB592400Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06240_06272 : List CellEndpoint := [
  ⟨3993706,4246926⟩,
  ⟨3993630,4246854⟩,
  ⟨3993554,4246783⟩,
  ⟨3993478,4246711⟩,
  ⟨3993402,4246639⟩,
  ⟨3993326,4246567⟩,
  ⟨3993250,4246495⟩,
  ⟨3993174,4246424⟩,
  ⟨3993099,4246352⟩,
  ⟨3993023,4246280⟩,
  ⟨3992947,4246208⟩,
  ⟨3992871,4246137⟩,
  ⟨3992795,4246065⟩,
  ⟨3992719,4245993⟩,
  ⟨3992643,4245921⟩,
  ⟨3992567,4245850⟩,
  ⟨3992492,4245778⟩,
  ⟨3992416,4245706⟩,
  ⟨3992340,4245635⟩,
  ⟨3992264,4245563⟩,
  ⟨3992188,4245492⟩,
  ⟨3992113,4245420⟩,
  ⟨3992037,4245348⟩,
  ⟨3991961,4245277⟩,
  ⟨3991885,4245205⟩,
  ⟨3991810,4245133⟩,
  ⟨3991734,4245062⟩,
  ⟨3991658,4244990⟩,
  ⟨3991582,4244919⟩,
  ⟨3991507,4244847⟩,
  ⟨3991431,4244776⟩,
  ⟨3991355,4244704⟩
]

theorem screenB592400Block06240_06272 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06240 screenB592400Boundary06272 screenB592400Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6240 screenB592400Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06272_06304 : List CellEndpoint := [
  ⟨3991280,4244633⟩,
  ⟨3991204,4244561⟩,
  ⟨3991129,4244490⟩,
  ⟨3991053,4244418⟩,
  ⟨3990977,4244347⟩,
  ⟨3990902,4244275⟩,
  ⟨3990826,4244204⟩,
  ⟨3990750,4244132⟩,
  ⟨3990675,4244061⟩,
  ⟨3990599,4243990⟩,
  ⟨3990524,4243918⟩,
  ⟨3990448,4243847⟩,
  ⟨3990373,4243775⟩,
  ⟨3990297,4243704⟩,
  ⟨3990222,4243633⟩,
  ⟨3990146,4243561⟩,
  ⟨3990071,4243490⟩,
  ⟨3989995,4243419⟩,
  ⟨3989920,4243347⟩,
  ⟨3989844,4243276⟩,
  ⟨3989769,4243205⟩,
  ⟨3989693,4243133⟩,
  ⟨3989618,4243062⟩,
  ⟨3989543,4242991⟩,
  ⟨3989467,4242919⟩,
  ⟨3989392,4242848⟩,
  ⟨3989316,4242777⟩,
  ⟨3989241,4242706⟩,
  ⟨3989166,4242634⟩,
  ⟨3989090,4242563⟩,
  ⟨3989015,4242492⟩,
  ⟨3988940,4242421⟩
]

theorem screenB592400Block06272_06304 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06272 screenB592400Boundary06304 screenB592400Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6272 screenB592400Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06304_06336 : List CellEndpoint := [
  ⟨3988864,4242350⟩,
  ⟨3988789,4242279⟩,
  ⟨3988714,4242207⟩,
  ⟨3988638,4242136⟩,
  ⟨3988563,4242065⟩,
  ⟨3988488,4241994⟩,
  ⟨3988413,4241923⟩,
  ⟨3988337,4241852⟩,
  ⟨3988262,4241781⟩,
  ⟨3988187,4241709⟩,
  ⟨3988112,4241638⟩,
  ⟨3988036,4241567⟩,
  ⟨3987961,4241496⟩,
  ⟨3987886,4241425⟩,
  ⟨3987811,4241354⟩,
  ⟨3987736,4241283⟩,
  ⟨3987661,4241212⟩,
  ⟨3987585,4241141⟩,
  ⟨3987510,4241070⟩,
  ⟨3987435,4240999⟩,
  ⟨3987360,4240928⟩,
  ⟨3987285,4240857⟩,
  ⟨3987210,4240786⟩,
  ⟨3987135,4240715⟩,
  ⟨3987060,4240644⟩,
  ⟨3986985,4240573⟩,
  ⟨3986910,4240502⟩,
  ⟨3986835,4240432⟩,
  ⟨3986760,4240361⟩,
  ⟨3986685,4240290⟩,
  ⟨3986610,4240219⟩,
  ⟨3986535,4240148⟩
]

theorem screenB592400Block06304_06336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06304 screenB592400Boundary06336 screenB592400Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6304 screenB592400Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06336_06368 : List CellEndpoint := [
  ⟨3986460,4240077⟩,
  ⟨3986385,4240006⟩,
  ⟨3986310,4239935⟩,
  ⟨3986235,4239865⟩,
  ⟨3986160,4239794⟩,
  ⟨3986085,4239723⟩,
  ⟨3986010,4239652⟩,
  ⟨3985935,4239581⟩,
  ⟨3985860,4239511⟩,
  ⟨3985785,4239440⟩,
  ⟨3985710,4239369⟩,
  ⟨3985636,4239298⟩,
  ⟨3985561,4239228⟩,
  ⟨3985486,4239157⟩,
  ⟨3985411,4239086⟩,
  ⟨3985336,4239015⟩,
  ⟨3985261,4238945⟩,
  ⟨3985187,4238874⟩,
  ⟨3985112,4238803⟩,
  ⟨3985037,4238733⟩,
  ⟨3984962,4238662⟩,
  ⟨3984888,4238591⟩,
  ⟨3984813,4238521⟩,
  ⟨3984738,4238450⟩,
  ⟨3984663,4238380⟩,
  ⟨3984589,4238309⟩,
  ⟨3984514,4238238⟩,
  ⟨3984439,4238168⟩,
  ⟨3984364,4238097⟩,
  ⟨3984290,4238027⟩,
  ⟨3984215,4237956⟩,
  ⟨3984140,4237885⟩
]

theorem screenB592400Block06336_06368 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06336 screenB592400Boundary06368 screenB592400Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6336 screenB592400Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06368_06400 : List CellEndpoint := [
  ⟨3984066,4237815⟩,
  ⟨3983991,4237744⟩,
  ⟨3983917,4237674⟩,
  ⟨3983842,4237603⟩,
  ⟨3983767,4237533⟩,
  ⟨3983693,4237462⟩,
  ⟨3983618,4237392⟩,
  ⟨3983544,4237321⟩,
  ⟨3983469,4237251⟩,
  ⟨3983394,4237181⟩,
  ⟨3983320,4237110⟩,
  ⟨3983245,4237040⟩,
  ⟨3983171,4236969⟩,
  ⟨3983096,4236899⟩,
  ⟨3983022,4236828⟩,
  ⟨3982947,4236758⟩,
  ⟨3982873,4236688⟩,
  ⟨3982798,4236617⟩,
  ⟨3982724,4236547⟩,
  ⟨3982650,4236477⟩,
  ⟨3982575,4236406⟩,
  ⟨3982501,4236336⟩,
  ⟨3982426,4236266⟩,
  ⟨3982352,4236195⟩,
  ⟨3982277,4236125⟩,
  ⟨3982203,4236055⟩,
  ⟨3982129,4235984⟩,
  ⟨3982054,4235914⟩,
  ⟨3981980,4235844⟩,
  ⟨3981906,4235774⟩,
  ⟨3981831,4235703⟩,
  ⟨3981757,4235633⟩
]

theorem screenB592400Block06368_06400 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06368 screenB592400Boundary06400 screenB592400Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6368 screenB592400Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06400_06432 : List CellEndpoint := [
  ⟨3981683,4235563⟩,
  ⟨3981608,4235493⟩,
  ⟨3981534,4235423⟩,
  ⟨3981460,4235352⟩,
  ⟨3981385,4235282⟩,
  ⟨3981311,4235212⟩,
  ⟨3981237,4235142⟩,
  ⟨3981163,4235072⟩,
  ⟨3981088,4235002⟩,
  ⟨3981014,4234931⟩,
  ⟨3980940,4234861⟩,
  ⟨3980866,4234791⟩,
  ⟨3980792,4234721⟩,
  ⟨3980717,4234651⟩,
  ⟨3980643,4234581⟩,
  ⟨3980569,4234511⟩,
  ⟨3980495,4234441⟩,
  ⟨3980421,4234371⟩,
  ⟨3980347,4234301⟩,
  ⟨3980272,4234231⟩,
  ⟨3980198,4234161⟩,
  ⟨3980124,4234091⟩,
  ⟨3980050,4234021⟩,
  ⟨3979976,4233951⟩,
  ⟨3979902,4233881⟩,
  ⟨3979828,4233811⟩,
  ⟨3979754,4233741⟩,
  ⟨3979680,4233671⟩,
  ⟨3979606,4233601⟩,
  ⟨3979532,4233531⟩,
  ⟨3979458,4233461⟩,
  ⟨3979384,4233391⟩
]

theorem screenB592400Block06400_06432 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06400 screenB592400Boundary06432 screenB592400Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6400 screenB592400Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06432_06464 : List CellEndpoint := [
  ⟨3979310,4233321⟩,
  ⟨3979236,4233251⟩,
  ⟨3979162,4233181⟩,
  ⟨3979088,4233112⟩,
  ⟨3979014,4233042⟩,
  ⟨3978940,4232972⟩,
  ⟨3978866,4232902⟩,
  ⟨3978792,4232832⟩,
  ⟨3978718,4232762⟩,
  ⟨3978644,4232692⟩,
  ⟨3978570,4232623⟩,
  ⟨3978497,4232553⟩,
  ⟨3978423,4232483⟩,
  ⟨3978349,4232413⟩,
  ⟨3978275,4232344⟩,
  ⟨3978201,4232274⟩,
  ⟨3978127,4232204⟩,
  ⟨3978054,4232134⟩,
  ⟨3977980,4232065⟩,
  ⟨3977906,4231995⟩,
  ⟨3977832,4231925⟩,
  ⟨3977758,4231855⟩,
  ⟨3977685,4231786⟩,
  ⟨3977611,4231716⟩,
  ⟨3977537,4231646⟩,
  ⟨3977463,4231577⟩,
  ⟨3977390,4231507⟩,
  ⟨3977316,4231437⟩,
  ⟨3977242,4231368⟩,
  ⟨3977169,4231298⟩,
  ⟨3977095,4231229⟩,
  ⟨3977021,4231159⟩
]

theorem screenB592400Block06432_06464 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06432 screenB592400Boundary06464 screenB592400Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6432 screenB592400Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06464_06496 : List CellEndpoint := [
  ⟨3976948,4231089⟩,
  ⟨3976874,4231020⟩,
  ⟨3976800,4230950⟩,
  ⟨3976727,4230881⟩,
  ⟨3976653,4230811⟩,
  ⟨3976579,4230742⟩,
  ⟨3976506,4230672⟩,
  ⟨3976432,4230603⟩,
  ⟨3976359,4230533⟩,
  ⟨3976285,4230464⟩,
  ⟨3976211,4230394⟩,
  ⟨3976138,4230325⟩,
  ⟨3976064,4230255⟩,
  ⟨3975991,4230186⟩,
  ⟨3975917,4230116⟩,
  ⟨3975844,4230047⟩,
  ⟨3975770,4229977⟩,
  ⟨3975697,4229908⟩,
  ⟨3975623,4229838⟩,
  ⟨3975550,4229769⟩,
  ⟨3975476,4229700⟩,
  ⟨3975403,4229630⟩,
  ⟨3975329,4229561⟩,
  ⟨3975256,4229492⟩,
  ⟨3975183,4229422⟩,
  ⟨3975109,4229353⟩,
  ⟨3975036,4229283⟩,
  ⟨3974962,4229214⟩,
  ⟨3974889,4229145⟩,
  ⟨3974816,4229076⟩,
  ⟨3974742,4229006⟩,
  ⟨3974669,4228937⟩
]

theorem screenB592400Block06464_06496 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06464 screenB592400Boundary06496 screenB592400Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6464 screenB592400Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06496_06528 : List CellEndpoint := [
  ⟨3974596,4228868⟩,
  ⟨3974522,4228798⟩,
  ⟨3974449,4228729⟩,
  ⟨3974376,4228660⟩,
  ⟨3974302,4228591⟩,
  ⟨3974229,4228521⟩,
  ⟨3974156,4228452⟩,
  ⟨3974082,4228383⟩,
  ⟨3974009,4228314⟩,
  ⟨3973936,4228245⟩,
  ⟨3973863,4228175⟩,
  ⟨3973789,4228106⟩,
  ⟨3973716,4228037⟩,
  ⟨3973643,4227968⟩,
  ⟨3973570,4227899⟩,
  ⟨3973497,4227830⟩,
  ⟨3973423,4227760⟩,
  ⟨3973350,4227691⟩,
  ⟨3973277,4227622⟩,
  ⟨3973204,4227553⟩,
  ⟨3973131,4227484⟩,
  ⟨3973058,4227415⟩,
  ⟨3972984,4227346⟩,
  ⟨3972911,4227277⟩,
  ⟨3972838,4227208⟩,
  ⟨3972765,4227139⟩,
  ⟨3972692,4227070⟩,
  ⟨3972619,4227001⟩,
  ⟨3972546,4226932⟩,
  ⟨3972473,4226863⟩,
  ⟨3972400,4226794⟩,
  ⟨3972327,4226725⟩
]

theorem screenB592400Block06496_06528 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06496 screenB592400Boundary06528 screenB592400Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6496 screenB592400Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06528_06560 : List CellEndpoint := [
  ⟨3972254,4226656⟩,
  ⟨3972181,4226587⟩,
  ⟨3972108,4226518⟩,
  ⟨3972035,4226449⟩,
  ⟨3971962,4226380⟩,
  ⟨3971889,4226311⟩,
  ⟨3971816,4226242⟩,
  ⟨3971743,4226173⟩,
  ⟨3971670,4226104⟩,
  ⟨3971597,4226035⟩,
  ⟨3971524,4225966⟩,
  ⟨3971451,4225898⟩,
  ⟨3971378,4225829⟩,
  ⟨3971305,4225760⟩,
  ⟨3971232,4225691⟩,
  ⟨3971160,4225622⟩,
  ⟨3971087,4225553⟩,
  ⟨3971014,4225485⟩,
  ⟨3970941,4225416⟩,
  ⟨3970868,4225347⟩,
  ⟨3970795,4225278⟩,
  ⟨3970722,4225209⟩,
  ⟨3970650,4225141⟩,
  ⟨3970577,4225072⟩,
  ⟨3970504,4225003⟩,
  ⟨3970431,4224934⟩,
  ⟨3970359,4224866⟩,
  ⟨3970286,4224797⟩,
  ⟨3970213,4224728⟩,
  ⟨3970140,4224660⟩,
  ⟨3970068,4224591⟩,
  ⟨3969995,4224522⟩
]

theorem screenB592400Block06528_06560 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06528 screenB592400Boundary06560 screenB592400Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6528 screenB592400Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06560_06592 : List CellEndpoint := [
  ⟨3969922,4224454⟩,
  ⟨3969849,4224385⟩,
  ⟨3969777,4224316⟩,
  ⟨3969704,4224248⟩,
  ⟨3969631,4224179⟩,
  ⟨3969559,4224110⟩,
  ⟨3969486,4224042⟩,
  ⟨3969413,4223973⟩,
  ⟨3969341,4223905⟩,
  ⟨3969268,4223836⟩,
  ⟨3969196,4223767⟩,
  ⟨3969123,4223699⟩,
  ⟨3969050,4223630⟩,
  ⟨3968978,4223562⟩,
  ⟨3968905,4223493⟩,
  ⟨3968833,4223425⟩,
  ⟨3968760,4223356⟩,
  ⟨3968688,4223288⟩,
  ⟨3968615,4223219⟩,
  ⟨3968542,4223151⟩,
  ⟨3968470,4223082⟩,
  ⟨3968397,4223014⟩,
  ⟨3968325,4222945⟩,
  ⟨3968252,4222877⟩,
  ⟨3968180,4222808⟩,
  ⟨3968108,4222740⟩,
  ⟨3968035,4222671⟩,
  ⟨3967963,4222603⟩,
  ⟨3967890,4222535⟩,
  ⟨3967818,4222466⟩,
  ⟨3967745,4222398⟩,
  ⟨3967673,4222329⟩
]

theorem screenB592400Block06560_06592 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06560 screenB592400Boundary06592 screenB592400Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6560 screenB592400Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06592_06624 : List CellEndpoint := [
  ⟨3967601,4222261⟩,
  ⟨3967528,4222193⟩,
  ⟨3967456,4222124⟩,
  ⟨3967383,4222056⟩,
  ⟨3967311,4221988⟩,
  ⟨3967239,4221919⟩,
  ⟨3967166,4221851⟩,
  ⟨3967094,4221783⟩,
  ⟨3967022,4221714⟩,
  ⟨3966949,4221646⟩,
  ⟨3966877,4221578⟩,
  ⟨3966805,4221510⟩,
  ⟨3966733,4221441⟩,
  ⟨3966660,4221373⟩,
  ⟨3966588,4221305⟩,
  ⟨3966516,4221237⟩,
  ⟨3966443,4221168⟩,
  ⟨3966371,4221100⟩,
  ⟨3966299,4221032⟩,
  ⟨3966227,4220964⟩,
  ⟨3966155,4220896⟩,
  ⟨3966082,4220827⟩,
  ⟨3966010,4220759⟩,
  ⟨3965938,4220691⟩,
  ⟨3965866,4220623⟩,
  ⟨3965794,4220555⟩,
  ⟨3965722,4220487⟩,
  ⟨3965649,4220419⟩,
  ⟨3965577,4220350⟩,
  ⟨3965505,4220282⟩,
  ⟨3965433,4220214⟩,
  ⟨3965361,4220146⟩
]

theorem screenB592400Block06592_06624 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06592 screenB592400Boundary06624 screenB592400Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6592 screenB592400Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06624_06656 : List CellEndpoint := [
  ⟨3965289,4220078⟩,
  ⟨3965217,4220010⟩,
  ⟨3965145,4219942⟩,
  ⟨3965073,4219874⟩,
  ⟨3965001,4219806⟩,
  ⟨3964929,4219738⟩,
  ⟨3964856,4219670⟩,
  ⟨3964784,4219602⟩,
  ⟨3964712,4219534⟩,
  ⟨3964640,4219466⟩,
  ⟨3964568,4219398⟩,
  ⟨3964496,4219330⟩,
  ⟨3964424,4219262⟩,
  ⟨3964353,4219194⟩,
  ⟨3964281,4219126⟩,
  ⟨3964209,4219058⟩,
  ⟨3964137,4218990⟩,
  ⟨3964065,4218922⟩,
  ⟨3963993,4218854⟩,
  ⟨3963921,4218787⟩,
  ⟨3963849,4218719⟩,
  ⟨3963777,4218651⟩,
  ⟨3963705,4218583⟩,
  ⟨3963633,4218515⟩,
  ⟨3963562,4218447⟩,
  ⟨3963490,4218379⟩,
  ⟨3963418,4218312⟩,
  ⟨3963346,4218244⟩,
  ⟨3963274,4218176⟩,
  ⟨3963202,4218108⟩,
  ⟨3963131,4218040⟩,
  ⟨3963059,4217973⟩
]

theorem screenB592400Block06624_06656 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06624 screenB592400Boundary06656 screenB592400Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6624 screenB592400Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06656_06688 : List CellEndpoint := [
  ⟨3962987,4217905⟩,
  ⟨3962915,4217837⟩,
  ⟨3962843,4217769⟩,
  ⟨3962772,4217701⟩,
  ⟨3962700,4217634⟩,
  ⟨3962628,4217566⟩,
  ⟨3962556,4217498⟩,
  ⟨3962485,4217431⟩,
  ⟨3962413,4217363⟩,
  ⟨3962341,4217295⟩,
  ⟨3962270,4217227⟩,
  ⟨3962198,4217160⟩,
  ⟨3962126,4217092⟩,
  ⟨3962055,4217024⟩,
  ⟨3961983,4216957⟩,
  ⟨3961911,4216889⟩,
  ⟨3961840,4216822⟩,
  ⟨3961768,4216754⟩,
  ⟨3961696,4216686⟩,
  ⟨3961625,4216619⟩,
  ⟨3961553,4216551⟩,
  ⟨3961482,4216484⟩,
  ⟨3961410,4216416⟩,
  ⟨3961339,4216348⟩,
  ⟨3961267,4216281⟩,
  ⟨3961195,4216213⟩,
  ⟨3961124,4216146⟩,
  ⟨3961052,4216078⟩,
  ⟨3960981,4216011⟩,
  ⟨3960909,4215943⟩,
  ⟨3960838,4215876⟩,
  ⟨3960766,4215808⟩
]

theorem screenB592400Block06656_06688 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06656 screenB592400Boundary06688 screenB592400Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6656 screenB592400Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06688_06720 : List CellEndpoint := [
  ⟨3960695,4215741⟩,
  ⟨3960623,4215673⟩,
  ⟨3960552,4215606⟩,
  ⟨3960481,4215538⟩,
  ⟨3960409,4215471⟩,
  ⟨3960338,4215403⟩,
  ⟨3960266,4215336⟩,
  ⟨3960195,4215269⟩,
  ⟨3960123,4215201⟩,
  ⟨3960052,4215134⟩,
  ⟨3959981,4215066⟩,
  ⟨3959909,4214999⟩,
  ⟨3959838,4214932⟩,
  ⟨3959767,4214864⟩,
  ⟨3959695,4214797⟩,
  ⟨3959624,4214730⟩,
  ⟨3959552,4214662⟩,
  ⟨3959481,4214595⟩,
  ⟨3959410,4214528⟩,
  ⟨3959339,4214460⟩,
  ⟨3959267,4214393⟩,
  ⟨3959196,4214326⟩,
  ⟨3959125,4214258⟩,
  ⟨3959053,4214191⟩,
  ⟨3958982,4214124⟩,
  ⟨3958911,4214057⟩,
  ⟨3958840,4213989⟩,
  ⟨3958768,4213922⟩,
  ⟨3958697,4213855⟩,
  ⟨3958626,4213788⟩,
  ⟨3958555,4213720⟩,
  ⟨3958484,4213653⟩
]

theorem screenB592400Block06688_06720 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06688 screenB592400Boundary06720 screenB592400Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6688 screenB592400Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06720_06752 : List CellEndpoint := [
  ⟨3958412,4213586⟩,
  ⟨3958341,4213519⟩,
  ⟨3958270,4213452⟩,
  ⟨3958199,4213385⟩,
  ⟨3958128,4213317⟩,
  ⟨3958057,4213250⟩,
  ⟨3957986,4213183⟩,
  ⟨3957914,4213116⟩,
  ⟨3957843,4213049⟩,
  ⟨3957772,4212982⟩,
  ⟨3957701,4212915⟩,
  ⟨3957630,4212848⟩,
  ⟨3957559,4212780⟩,
  ⟨3957488,4212713⟩,
  ⟨3957417,4212646⟩,
  ⟨3957346,4212579⟩,
  ⟨3957275,4212512⟩,
  ⟨3957204,4212445⟩,
  ⟨3957133,4212378⟩,
  ⟨3957062,4212311⟩,
  ⟨3956991,4212244⟩,
  ⟨3956920,4212177⟩,
  ⟨3956849,4212110⟩,
  ⟨3956778,4212043⟩,
  ⟨3956707,4211976⟩,
  ⟨3956636,4211909⟩,
  ⟨3956565,4211842⟩,
  ⟨3956494,4211775⟩,
  ⟨3956423,4211708⟩,
  ⟨3956352,4211641⟩,
  ⟨3956281,4211574⟩,
  ⟨3956210,4211508⟩
]

theorem screenB592400Block06720_06752 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06720 screenB592400Boundary06752 screenB592400Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6720 screenB592400Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06752_06784 : List CellEndpoint := [
  ⟨3956140,4211441⟩,
  ⟨3956069,4211374⟩,
  ⟨3955998,4211307⟩,
  ⟨3955927,4211240⟩,
  ⟨3955856,4211173⟩,
  ⟨3955785,4211106⟩,
  ⟨3955714,4211039⟩,
  ⟨3955644,4210973⟩,
  ⟨3955573,4210906⟩,
  ⟨3955502,4210839⟩,
  ⟨3955431,4210772⟩,
  ⟨3955360,4210705⟩,
  ⟨3955290,4210638⟩,
  ⟨3955219,4210572⟩,
  ⟨3955148,4210505⟩,
  ⟨3955077,4210438⟩,
  ⟨3955007,4210371⟩,
  ⟨3954936,4210305⟩,
  ⟨3954865,4210238⟩,
  ⟨3954794,4210171⟩,
  ⟨3954724,4210104⟩,
  ⟨3954653,4210038⟩,
  ⟨3954582,4209971⟩,
  ⟨3954512,4209904⟩,
  ⟨3954441,4209838⟩,
  ⟨3954370,4209771⟩,
  ⟨3954300,4209704⟩,
  ⟨3954229,4209638⟩,
  ⟨3954158,4209571⟩,
  ⟨3954088,4209504⟩,
  ⟨3954017,4209438⟩,
  ⟨3953947,4209371⟩
]

theorem screenB592400Block06752_06784 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06752 screenB592400Boundary06784 screenB592400Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6752 screenB592400Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06784_06816 : List CellEndpoint := [
  ⟨3953876,4209304⟩,
  ⟨3953806,4209238⟩,
  ⟨3953735,4209171⟩,
  ⟨3953664,4209105⟩,
  ⟨3953594,4209038⟩,
  ⟨3953523,4208971⟩,
  ⟨3953453,4208905⟩,
  ⟨3953382,4208838⟩,
  ⟨3953312,4208772⟩,
  ⟨3953241,4208705⟩,
  ⟨3953171,4208639⟩,
  ⟨3953100,4208572⟩,
  ⟨3953030,4208506⟩,
  ⟨3952959,4208439⟩,
  ⟨3952889,4208373⟩,
  ⟨3952818,4208306⟩,
  ⟨3952748,4208240⟩,
  ⟨3952678,4208173⟩,
  ⟨3952607,4208107⟩,
  ⟨3952537,4208040⟩,
  ⟨3952466,4207974⟩,
  ⟨3952396,4207907⟩,
  ⟨3952325,4207841⟩,
  ⟨3952255,4207775⟩,
  ⟨3952185,4207708⟩,
  ⟨3952114,4207642⟩,
  ⟨3952044,4207575⟩,
  ⟨3951974,4207509⟩,
  ⟨3951903,4207443⟩,
  ⟨3951833,4207376⟩,
  ⟨3951763,4207310⟩,
  ⟨3951692,4207244⟩
]

theorem screenB592400Block06784_06816 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06784 screenB592400Boundary06816 screenB592400Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6784 screenB592400Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06816_06848 : List CellEndpoint := [
  ⟨3951622,4207177⟩,
  ⟨3951552,4207111⟩,
  ⟨3951482,4207045⟩,
  ⟨3951411,4206978⟩,
  ⟨3951341,4206912⟩,
  ⟨3951271,4206846⟩,
  ⟨3951201,4206779⟩,
  ⟨3951130,4206713⟩,
  ⟨3951060,4206647⟩,
  ⟨3950990,4206581⟩,
  ⟨3950920,4206514⟩,
  ⟨3950849,4206448⟩,
  ⟨3950779,4206382⟩,
  ⟨3950709,4206316⟩,
  ⟨3950639,4206249⟩,
  ⟨3950569,4206183⟩,
  ⟨3950499,4206117⟩,
  ⟨3950428,4206051⟩,
  ⟨3950358,4205985⟩,
  ⟨3950288,4205918⟩,
  ⟨3950218,4205852⟩,
  ⟨3950148,4205786⟩,
  ⟨3950078,4205720⟩,
  ⟨3950008,4205654⟩,
  ⟨3949938,4205588⟩,
  ⟨3949868,4205522⟩,
  ⟨3949798,4205455⟩,
  ⟨3949727,4205389⟩,
  ⟨3949657,4205323⟩,
  ⟨3949587,4205257⟩,
  ⟨3949517,4205191⟩,
  ⟨3949447,4205125⟩
]

theorem screenB592400Block06816_06848 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06816 screenB592400Boundary06848 screenB592400Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6816 screenB592400Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06848_06880 : List CellEndpoint := [
  ⟨3949377,4205059⟩,
  ⟨3949307,4204993⟩,
  ⟨3949237,4204927⟩,
  ⟨3949167,4204861⟩,
  ⟨3949097,4204795⟩,
  ⟨3949027,4204729⟩,
  ⟨3948957,4204663⟩,
  ⟨3948887,4204597⟩,
  ⟨3948818,4204531⟩,
  ⟨3948748,4204465⟩,
  ⟨3948678,4204399⟩,
  ⟨3948608,4204333⟩,
  ⟨3948538,4204267⟩,
  ⟨3948468,4204201⟩,
  ⟨3948398,4204135⟩,
  ⟨3948328,4204069⟩,
  ⟨3948258,4204003⟩,
  ⟨3948189,4203937⟩,
  ⟨3948119,4203871⟩,
  ⟨3948049,4203806⟩,
  ⟨3947979,4203740⟩,
  ⟨3947909,4203674⟩,
  ⟨3947839,4203608⟩,
  ⟨3947770,4203542⟩,
  ⟨3947700,4203476⟩,
  ⟨3947630,4203410⟩,
  ⟨3947560,4203345⟩,
  ⟨3947490,4203279⟩,
  ⟨3947421,4203213⟩,
  ⟨3947351,4203147⟩,
  ⟨3947281,4203081⟩,
  ⟨3947211,4203015⟩
]

theorem screenB592400Block06848_06880 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06848 screenB592400Boundary06880 screenB592400Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6848 screenB592400Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06880_06912 : List CellEndpoint := [
  ⟨3947142,4202950⟩,
  ⟨3947072,4202884⟩,
  ⟨3947002,4202818⟩,
  ⟨3946933,4202752⟩,
  ⟨3946863,4202687⟩,
  ⟨3946793,4202621⟩,
  ⟨3946724,4202555⟩,
  ⟨3946654,4202489⟩,
  ⟨3946584,4202424⟩,
  ⟨3946515,4202358⟩,
  ⟨3946445,4202292⟩,
  ⟨3946375,4202227⟩,
  ⟨3946306,4202161⟩,
  ⟨3946236,4202095⟩,
  ⟨3946167,4202030⟩,
  ⟨3946097,4201964⟩,
  ⟨3946027,4201898⟩,
  ⟨3945958,4201833⟩,
  ⟨3945888,4201767⟩,
  ⟨3945819,4201701⟩,
  ⟨3945749,4201636⟩,
  ⟨3945680,4201570⟩,
  ⟨3945610,4201505⟩,
  ⟨3945541,4201439⟩,
  ⟨3945471,4201374⟩,
  ⟨3945402,4201308⟩,
  ⟨3945332,4201242⟩,
  ⟨3945263,4201177⟩,
  ⟨3945193,4201111⟩,
  ⟨3945124,4201046⟩,
  ⟨3945054,4200980⟩,
  ⟨3944985,4200915⟩
]

theorem screenB592400Block06880_06912 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06880 screenB592400Boundary06912 screenB592400Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6880 screenB592400Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06912_06944 : List CellEndpoint := [
  ⟨3944915,4200849⟩,
  ⟨3944846,4200784⟩,
  ⟨3944776,4200718⟩,
  ⟨3944707,4200653⟩,
  ⟨3944638,4200587⟩,
  ⟨3944568,4200522⟩,
  ⟨3944499,4200456⟩,
  ⟨3944430,4200391⟩,
  ⟨3944360,4200325⟩,
  ⟨3944291,4200260⟩,
  ⟨3944221,4200195⟩,
  ⟨3944152,4200129⟩,
  ⟨3944083,4200064⟩,
  ⟨3944013,4199998⟩,
  ⟨3943944,4199933⟩,
  ⟨3943875,4199868⟩,
  ⟨3943806,4199802⟩,
  ⟨3943736,4199737⟩,
  ⟨3943667,4199672⟩,
  ⟨3943598,4199606⟩,
  ⟨3943528,4199541⟩,
  ⟨3943459,4199476⟩,
  ⟨3943390,4199410⟩,
  ⟨3943321,4199345⟩,
  ⟨3943252,4199280⟩,
  ⟨3943182,4199214⟩,
  ⟨3943113,4199149⟩,
  ⟨3943044,4199084⟩,
  ⟨3942975,4199019⟩,
  ⟨3942906,4198953⟩,
  ⟨3942836,4198888⟩,
  ⟨3942767,4198823⟩
]

theorem screenB592400Block06912_06944 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06912 screenB592400Boundary06944 screenB592400Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6912 screenB592400Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06944_06976 : List CellEndpoint := [
  ⟨3942698,4198758⟩,
  ⟨3942629,4198692⟩,
  ⟨3942560,4198627⟩,
  ⟨3942491,4198562⟩,
  ⟨3942421,4198497⟩,
  ⟨3942352,4198431⟩,
  ⟨3942283,4198366⟩,
  ⟨3942214,4198301⟩,
  ⟨3942145,4198236⟩,
  ⟨3942076,4198171⟩,
  ⟨3942007,4198106⟩,
  ⟨3941938,4198041⟩,
  ⟨3941869,4197975⟩,
  ⟨3941800,4197910⟩,
  ⟨3941731,4197845⟩,
  ⟨3941662,4197780⟩,
  ⟨3941593,4197715⟩,
  ⟨3941524,4197650⟩,
  ⟨3941455,4197585⟩,
  ⟨3941386,4197520⟩,
  ⟨3941317,4197455⟩,
  ⟨3941248,4197390⟩,
  ⟨3941179,4197325⟩,
  ⟨3941110,4197259⟩,
  ⟨3941041,4197194⟩,
  ⟨3940972,4197129⟩,
  ⟨3940903,4197064⟩,
  ⟨3940834,4196999⟩,
  ⟨3940765,4196934⟩,
  ⟨3940696,4196869⟩,
  ⟨3940627,4196804⟩,
  ⟨3940558,4196739⟩
]

theorem screenB592400Block06944_06976 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06944 screenB592400Boundary06976 screenB592400Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6944 screenB592400Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06976_07008 : List CellEndpoint := [
  ⟨3940490,4196674⟩,
  ⟨3940421,4196610⟩,
  ⟨3940352,4196545⟩,
  ⟨3940283,4196480⟩,
  ⟨3940214,4196415⟩,
  ⟨3940145,4196350⟩,
  ⟨3940076,4196285⟩,
  ⟨3940008,4196220⟩,
  ⟨3939939,4196155⟩,
  ⟨3939870,4196090⟩,
  ⟨3939801,4196025⟩,
  ⟨3939732,4195960⟩,
  ⟨3939664,4195896⟩,
  ⟨3939595,4195831⟩,
  ⟨3939526,4195766⟩,
  ⟨3939457,4195701⟩,
  ⟨3939389,4195636⟩,
  ⟨3939320,4195571⟩,
  ⟨3939251,4195507⟩,
  ⟨3939182,4195442⟩,
  ⟨3939114,4195377⟩,
  ⟨3939045,4195312⟩,
  ⟨3938976,4195247⟩,
  ⟨3938908,4195183⟩,
  ⟨3938839,4195118⟩,
  ⟨3938770,4195053⟩,
  ⟨3938702,4194988⟩,
  ⟨3938633,4194924⟩,
  ⟨3938564,4194859⟩,
  ⟨3938496,4194794⟩,
  ⟨3938427,4194729⟩,
  ⟨3938359,4194665⟩
]

theorem screenB592400Block06976_07008 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06976 screenB592400Boundary07008 screenB592400Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6976 screenB592400Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07008_07040 : List CellEndpoint := [
  ⟨3938290,4194600⟩,
  ⟨3938221,4194535⟩,
  ⟨3938153,4194471⟩,
  ⟨3938084,4194406⟩,
  ⟨3938016,4194341⟩,
  ⟨3937947,4194277⟩,
  ⟨3937879,4194212⟩,
  ⟨3937810,4194147⟩,
  ⟨3937741,4194083⟩,
  ⟨3937673,4194018⟩,
  ⟨3937604,4193954⟩,
  ⟨3937536,4193889⟩,
  ⟨3937467,4193824⟩,
  ⟨3937399,4193760⟩,
  ⟨3937330,4193695⟩,
  ⟨3937262,4193631⟩,
  ⟨3937193,4193566⟩,
  ⟨3937125,4193501⟩,
  ⟨3937057,4193437⟩,
  ⟨3936988,4193372⟩,
  ⟨3936920,4193308⟩,
  ⟨3936851,4193243⟩,
  ⟨3936783,4193179⟩,
  ⟨3936714,4193114⟩,
  ⟨3936646,4193050⟩,
  ⟨3936578,4192985⟩,
  ⟨3936509,4192921⟩,
  ⟨3936441,4192856⟩,
  ⟨3936373,4192792⟩,
  ⟨3936304,4192727⟩,
  ⟨3936236,4192663⟩,
  ⟨3936168,4192599⟩
]

theorem screenB592400Block07008_07040 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07008 screenB592400Boundary07040 screenB592400Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7008 screenB592400Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07040_07072 : List CellEndpoint := [
  ⟨3936099,4192534⟩,
  ⟨3936031,4192470⟩,
  ⟨3935963,4192405⟩,
  ⟨3935894,4192341⟩,
  ⟨3935826,4192276⟩,
  ⟨3935758,4192212⟩,
  ⟨3935690,4192148⟩,
  ⟨3935621,4192083⟩,
  ⟨3935553,4192019⟩,
  ⟨3935485,4191955⟩,
  ⟨3935416,4191890⟩,
  ⟨3935348,4191826⟩,
  ⟨3935280,4191762⟩,
  ⟨3935212,4191697⟩,
  ⟨3935144,4191633⟩,
  ⟨3935075,4191569⟩,
  ⟨3935007,4191504⟩,
  ⟨3934939,4191440⟩,
  ⟨3934871,4191376⟩,
  ⟨3934803,4191311⟩,
  ⟨3934735,4191247⟩,
  ⟨3934666,4191183⟩,
  ⟨3934598,4191119⟩,
  ⟨3934530,4191054⟩,
  ⟨3934462,4190990⟩,
  ⟨3934394,4190926⟩,
  ⟨3934326,4190862⟩,
  ⟨3934258,4190798⟩,
  ⟨3934190,4190733⟩,
  ⟨3934121,4190669⟩,
  ⟨3934053,4190605⟩,
  ⟨3933985,4190541⟩
]

theorem screenB592400Block07040_07072 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07040 screenB592400Boundary07072 screenB592400Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7040 screenB592400Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07072_07104 : List CellEndpoint := [
  ⟨3933917,4190477⟩,
  ⟨3933849,4190413⟩,
  ⟨3933781,4190348⟩,
  ⟨3933713,4190284⟩,
  ⟨3933645,4190220⟩,
  ⟨3933577,4190156⟩,
  ⟨3933509,4190092⟩,
  ⟨3933441,4190028⟩,
  ⟨3933373,4189964⟩,
  ⟨3933305,4189900⟩,
  ⟨3933237,4189835⟩,
  ⟨3933169,4189771⟩,
  ⟨3933101,4189707⟩,
  ⟨3933033,4189643⟩,
  ⟨3932965,4189579⟩,
  ⟨3932897,4189515⟩,
  ⟨3932829,4189451⟩,
  ⟨3932761,4189387⟩,
  ⟨3932694,4189323⟩,
  ⟨3932626,4189259⟩,
  ⟨3932558,4189195⟩,
  ⟨3932490,4189131⟩,
  ⟨3932422,4189067⟩,
  ⟨3932354,4189003⟩,
  ⟨3932286,4188939⟩,
  ⟨3932218,4188875⟩,
  ⟨3932151,4188811⟩,
  ⟨3932083,4188747⟩,
  ⟨3932015,4188683⟩,
  ⟨3931947,4188619⟩,
  ⟨3931879,4188555⟩,
  ⟨3931812,4188491⟩
]

theorem screenB592400Block07072_07104 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07072 screenB592400Boundary07104 screenB592400Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7072 screenB592400Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07104_07136 : List CellEndpoint := [
  ⟨3931744,4188428⟩,
  ⟨3931676,4188364⟩,
  ⟨3931608,4188300⟩,
  ⟨3931540,4188236⟩,
  ⟨3931473,4188172⟩,
  ⟨3931405,4188108⟩,
  ⟨3931337,4188044⟩,
  ⟨3931269,4187980⟩,
  ⟨3931202,4187917⟩,
  ⟨3931134,4187853⟩,
  ⟨3931066,4187789⟩,
  ⟨3930999,4187725⟩,
  ⟨3930931,4187661⟩,
  ⟨3930863,4187598⟩,
  ⟨3930796,4187534⟩,
  ⟨3930728,4187470⟩,
  ⟨3930660,4187406⟩,
  ⟨3930593,4187342⟩,
  ⟨3930525,4187279⟩,
  ⟨3930457,4187215⟩,
  ⟨3930390,4187151⟩,
  ⟨3930322,4187087⟩,
  ⟨3930255,4187024⟩,
  ⟨3930187,4186960⟩,
  ⟨3930119,4186896⟩,
  ⟨3930052,4186833⟩,
  ⟨3929984,4186769⟩,
  ⟨3929917,4186705⟩,
  ⟨3929849,4186641⟩,
  ⟨3929782,4186578⟩,
  ⟨3929714,4186514⟩,
  ⟨3929646,4186450⟩
]

theorem screenB592400Block07104_07136 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07104 screenB592400Boundary07136 screenB592400Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7104 screenB592400Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows07136_07168 : List CellEndpoint := [
  ⟨3929579,4186387⟩,
  ⟨3929511,4186323⟩,
  ⟨3929444,4186260⟩,
  ⟨3929376,4186196⟩,
  ⟨3929309,4186132⟩,
  ⟨3929241,4186069⟩,
  ⟨3929174,4186005⟩,
  ⟨3929107,4185941⟩,
  ⟨3929039,4185878⟩,
  ⟨3928972,4185814⟩,
  ⟨3928904,4185751⟩,
  ⟨3928837,4185687⟩,
  ⟨3928769,4185624⟩,
  ⟨3928702,4185560⟩,
  ⟨3928635,4185497⟩,
  ⟨3928567,4185433⟩,
  ⟨3928500,4185369⟩,
  ⟨3928432,4185306⟩,
  ⟨3928365,4185242⟩,
  ⟨3928298,4185179⟩,
  ⟨3928230,4185115⟩,
  ⟨3928163,4185052⟩,
  ⟨3928096,4184989⟩,
  ⟨3928028,4184925⟩,
  ⟨3927961,4184862⟩,
  ⟨3927894,4184798⟩,
  ⟨3927826,4184735⟩,
  ⟨3927759,4184671⟩,
  ⟨3927692,4184608⟩,
  ⟨3927624,4184544⟩,
  ⟨3927557,4184481⟩,
  ⟨3927490,4184418⟩
]

theorem screenB592400Block07136_07168 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07136 screenB592400Boundary07168 screenB592400Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 7136 screenB592400Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06144_06208 : List CellEndpoint := screenB592400Rows06144_06176++screenB592400Rows06176_06208
theorem screenB592400Block06144_06208 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06144 screenB592400Boundary06208 screenB592400Rows06144_06208 :=
  screenB592400Block06144_06176.append screenB592400Block06176_06208

def screenB592400Rows06208_06272 : List CellEndpoint := screenB592400Rows06208_06240++screenB592400Rows06240_06272
theorem screenB592400Block06208_06272 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06208 screenB592400Boundary06272 screenB592400Rows06208_06272 :=
  screenB592400Block06208_06240.append screenB592400Block06240_06272

def screenB592400Rows06144_06272 : List CellEndpoint := screenB592400Rows06144_06208++screenB592400Rows06208_06272
theorem screenB592400Block06144_06272 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06144 screenB592400Boundary06272 screenB592400Rows06144_06272 :=
  screenB592400Block06144_06208.append screenB592400Block06208_06272

def screenB592400Rows06272_06336 : List CellEndpoint := screenB592400Rows06272_06304++screenB592400Rows06304_06336
theorem screenB592400Block06272_06336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06272 screenB592400Boundary06336 screenB592400Rows06272_06336 :=
  screenB592400Block06272_06304.append screenB592400Block06304_06336

def screenB592400Rows06336_06400 : List CellEndpoint := screenB592400Rows06336_06368++screenB592400Rows06368_06400
theorem screenB592400Block06336_06400 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06336 screenB592400Boundary06400 screenB592400Rows06336_06400 :=
  screenB592400Block06336_06368.append screenB592400Block06368_06400

def screenB592400Rows06272_06400 : List CellEndpoint := screenB592400Rows06272_06336++screenB592400Rows06336_06400
theorem screenB592400Block06272_06400 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06272 screenB592400Boundary06400 screenB592400Rows06272_06400 :=
  screenB592400Block06272_06336.append screenB592400Block06336_06400

def screenB592400Rows06144_06400 : List CellEndpoint := screenB592400Rows06144_06272++screenB592400Rows06272_06400
theorem screenB592400Block06144_06400 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06144 screenB592400Boundary06400 screenB592400Rows06144_06400 :=
  screenB592400Block06144_06272.append screenB592400Block06272_06400

def screenB592400Rows06400_06464 : List CellEndpoint := screenB592400Rows06400_06432++screenB592400Rows06432_06464
theorem screenB592400Block06400_06464 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06400 screenB592400Boundary06464 screenB592400Rows06400_06464 :=
  screenB592400Block06400_06432.append screenB592400Block06432_06464

def screenB592400Rows06464_06528 : List CellEndpoint := screenB592400Rows06464_06496++screenB592400Rows06496_06528
theorem screenB592400Block06464_06528 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06464 screenB592400Boundary06528 screenB592400Rows06464_06528 :=
  screenB592400Block06464_06496.append screenB592400Block06496_06528

def screenB592400Rows06400_06528 : List CellEndpoint := screenB592400Rows06400_06464++screenB592400Rows06464_06528
theorem screenB592400Block06400_06528 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06400 screenB592400Boundary06528 screenB592400Rows06400_06528 :=
  screenB592400Block06400_06464.append screenB592400Block06464_06528

def screenB592400Rows06528_06592 : List CellEndpoint := screenB592400Rows06528_06560++screenB592400Rows06560_06592
theorem screenB592400Block06528_06592 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06528 screenB592400Boundary06592 screenB592400Rows06528_06592 :=
  screenB592400Block06528_06560.append screenB592400Block06560_06592

def screenB592400Rows06592_06656 : List CellEndpoint := screenB592400Rows06592_06624++screenB592400Rows06624_06656
theorem screenB592400Block06592_06656 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06592 screenB592400Boundary06656 screenB592400Rows06592_06656 :=
  screenB592400Block06592_06624.append screenB592400Block06624_06656

def screenB592400Rows06528_06656 : List CellEndpoint := screenB592400Rows06528_06592++screenB592400Rows06592_06656
theorem screenB592400Block06528_06656 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06528 screenB592400Boundary06656 screenB592400Rows06528_06656 :=
  screenB592400Block06528_06592.append screenB592400Block06592_06656

def screenB592400Rows06400_06656 : List CellEndpoint := screenB592400Rows06400_06528++screenB592400Rows06528_06656
theorem screenB592400Block06400_06656 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06400 screenB592400Boundary06656 screenB592400Rows06400_06656 :=
  screenB592400Block06400_06528.append screenB592400Block06528_06656

def screenB592400Rows06144_06656 : List CellEndpoint := screenB592400Rows06144_06400++screenB592400Rows06400_06656
theorem screenB592400Block06144_06656 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06144 screenB592400Boundary06656 screenB592400Rows06144_06656 :=
  screenB592400Block06144_06400.append screenB592400Block06400_06656

def screenB592400Rows06656_06720 : List CellEndpoint := screenB592400Rows06656_06688++screenB592400Rows06688_06720
theorem screenB592400Block06656_06720 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06656 screenB592400Boundary06720 screenB592400Rows06656_06720 :=
  screenB592400Block06656_06688.append screenB592400Block06688_06720

def screenB592400Rows06720_06784 : List CellEndpoint := screenB592400Rows06720_06752++screenB592400Rows06752_06784
theorem screenB592400Block06720_06784 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06720 screenB592400Boundary06784 screenB592400Rows06720_06784 :=
  screenB592400Block06720_06752.append screenB592400Block06752_06784

def screenB592400Rows06656_06784 : List CellEndpoint := screenB592400Rows06656_06720++screenB592400Rows06720_06784
theorem screenB592400Block06656_06784 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06656 screenB592400Boundary06784 screenB592400Rows06656_06784 :=
  screenB592400Block06656_06720.append screenB592400Block06720_06784

def screenB592400Rows06784_06848 : List CellEndpoint := screenB592400Rows06784_06816++screenB592400Rows06816_06848
theorem screenB592400Block06784_06848 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06784 screenB592400Boundary06848 screenB592400Rows06784_06848 :=
  screenB592400Block06784_06816.append screenB592400Block06816_06848

def screenB592400Rows06848_06912 : List CellEndpoint := screenB592400Rows06848_06880++screenB592400Rows06880_06912
theorem screenB592400Block06848_06912 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06848 screenB592400Boundary06912 screenB592400Rows06848_06912 :=
  screenB592400Block06848_06880.append screenB592400Block06880_06912

def screenB592400Rows06784_06912 : List CellEndpoint := screenB592400Rows06784_06848++screenB592400Rows06848_06912
theorem screenB592400Block06784_06912 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06784 screenB592400Boundary06912 screenB592400Rows06784_06912 :=
  screenB592400Block06784_06848.append screenB592400Block06848_06912

def screenB592400Rows06656_06912 : List CellEndpoint := screenB592400Rows06656_06784++screenB592400Rows06784_06912
theorem screenB592400Block06656_06912 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06656 screenB592400Boundary06912 screenB592400Rows06656_06912 :=
  screenB592400Block06656_06784.append screenB592400Block06784_06912

def screenB592400Rows06912_06976 : List CellEndpoint := screenB592400Rows06912_06944++screenB592400Rows06944_06976
theorem screenB592400Block06912_06976 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06912 screenB592400Boundary06976 screenB592400Rows06912_06976 :=
  screenB592400Block06912_06944.append screenB592400Block06944_06976

def screenB592400Rows06976_07040 : List CellEndpoint := screenB592400Rows06976_07008++screenB592400Rows07008_07040
theorem screenB592400Block06976_07040 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06976 screenB592400Boundary07040 screenB592400Rows06976_07040 :=
  screenB592400Block06976_07008.append screenB592400Block07008_07040

def screenB592400Rows06912_07040 : List CellEndpoint := screenB592400Rows06912_06976++screenB592400Rows06976_07040
theorem screenB592400Block06912_07040 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06912 screenB592400Boundary07040 screenB592400Rows06912_07040 :=
  screenB592400Block06912_06976.append screenB592400Block06976_07040

def screenB592400Rows07040_07104 : List CellEndpoint := screenB592400Rows07040_07072++screenB592400Rows07072_07104
theorem screenB592400Block07040_07104 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07040 screenB592400Boundary07104 screenB592400Rows07040_07104 :=
  screenB592400Block07040_07072.append screenB592400Block07072_07104

def screenB592400Rows07104_07168 : List CellEndpoint := screenB592400Rows07104_07136++screenB592400Rows07136_07168
theorem screenB592400Block07104_07168 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07104 screenB592400Boundary07168 screenB592400Rows07104_07168 :=
  screenB592400Block07104_07136.append screenB592400Block07136_07168

def screenB592400Rows07040_07168 : List CellEndpoint := screenB592400Rows07040_07104++screenB592400Rows07104_07168
theorem screenB592400Block07040_07168 : GridCertificateBlock screenB592400Parameters screenB592400Boundary07040 screenB592400Boundary07168 screenB592400Rows07040_07168 :=
  screenB592400Block07040_07104.append screenB592400Block07104_07168

def screenB592400Rows06912_07168 : List CellEndpoint := screenB592400Rows06912_07040++screenB592400Rows07040_07168
theorem screenB592400Block06912_07168 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06912 screenB592400Boundary07168 screenB592400Rows06912_07168 :=
  screenB592400Block06912_07040.append screenB592400Block07040_07168

def screenB592400Rows06656_07168 : List CellEndpoint := screenB592400Rows06656_06912++screenB592400Rows06912_07168
theorem screenB592400Block06656_07168 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06656 screenB592400Boundary07168 screenB592400Rows06656_07168 :=
  screenB592400Block06656_06912.append screenB592400Block06912_07168

def screenB592400Rows06144_07168 : List CellEndpoint := screenB592400Rows06144_06656++screenB592400Rows06656_07168
theorem screenB592400Block06144_07168 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06144 screenB592400Boundary07168 screenB592400Rows06144_07168 :=
  screenB592400Block06144_06656.append screenB592400Block06656_07168

end V8.RealModel.ScreenGrid
