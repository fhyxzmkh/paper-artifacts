import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows04608_04640 : List CellEndpoint := [
  ⟨3938702,4194935⟩,
  ⟨3938598,4194836⟩,
  ⟨3938493,4194738⟩,
  ⟨3938389,4194639⟩,
  ⟨3938285,4194541⟩,
  ⟨3938181,4194443⟩,
  ⟨3938077,4194345⟩,
  ⟨3937973,4194246⟩,
  ⟨3937869,4194148⟩,
  ⟨3937765,4194050⟩,
  ⟨3937661,4193952⟩,
  ⟨3937557,4193853⟩,
  ⟨3937453,4193755⟩,
  ⟨3937350,4193657⟩,
  ⟨3937246,4193559⟩,
  ⟨3937142,4193461⟩,
  ⟨3937038,4193363⟩,
  ⟨3936934,4193265⟩,
  ⟨3936830,4193167⟩,
  ⟨3936727,4193069⟩,
  ⟨3936623,4192971⟩,
  ⟨3936519,4192873⟩,
  ⟨3936415,4192775⟩,
  ⟨3936312,4192677⟩,
  ⟨3936208,4192579⟩,
  ⟨3936104,4192481⟩,
  ⟨3936001,4192383⟩,
  ⟨3935897,4192285⟩,
  ⟨3935794,4192187⟩,
  ⟨3935690,4192090⟩,
  ⟨3935587,4191992⟩,
  ⟨3935483,4191894⟩
]

theorem screenA268900Block04608_04640 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04608 screenA268900Boundary04640 screenA268900Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4608 screenA268900Rows04608_04640 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04640_04672 : List CellEndpoint := [
  ⟨3935379,4191796⟩,
  ⟨3935276,4191698⟩,
  ⟨3935173,4191601⟩,
  ⟨3935069,4191503⟩,
  ⟨3934966,4191405⟩,
  ⟨3934862,4191308⟩,
  ⟨3934759,4191210⟩,
  ⟨3934655,4191112⟩,
  ⟨3934552,4191015⟩,
  ⟨3934449,4190917⟩,
  ⟨3934345,4190819⟩,
  ⟨3934242,4190722⟩,
  ⟨3934139,4190624⟩,
  ⟨3934036,4190527⟩,
  ⟨3933932,4190429⟩,
  ⟨3933829,4190332⟩,
  ⟨3933726,4190234⟩,
  ⟨3933623,4190137⟩,
  ⟨3933520,4190039⟩,
  ⟨3933417,4189942⟩,
  ⟨3933313,4189845⟩,
  ⟨3933210,4189747⟩,
  ⟨3933107,4189650⟩,
  ⟨3933004,4189553⟩,
  ⟨3932901,4189455⟩,
  ⟨3932798,4189358⟩,
  ⟨3932695,4189261⟩,
  ⟨3932592,4189163⟩,
  ⟨3932489,4189066⟩,
  ⟨3932386,4188969⟩,
  ⟨3932283,4188872⟩,
  ⟨3932180,4188774⟩
]

theorem screenA268900Block04640_04672 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04640 screenA268900Boundary04672 screenA268900Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4640 screenA268900Rows04640_04672 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04672_04704 : List CellEndpoint := [
  ⟨3932078,4188677⟩,
  ⟨3931975,4188580⟩,
  ⟨3931872,4188483⟩,
  ⟨3931769,4188386⟩,
  ⟨3931666,4188289⟩,
  ⟨3931563,4188192⟩,
  ⟨3931461,4188095⟩,
  ⟨3931358,4187998⟩,
  ⟨3931255,4187901⟩,
  ⟨3931152,4187804⟩,
  ⟨3931050,4187707⟩,
  ⟨3930947,4187610⟩,
  ⟨3930844,4187513⟩,
  ⟨3930742,4187416⟩,
  ⟨3930639,4187319⟩,
  ⟨3930537,4187222⟩,
  ⟨3930434,4187125⟩,
  ⟨3930332,4187028⟩,
  ⟨3930229,4186931⟩,
  ⟨3930126,4186835⟩,
  ⟨3930024,4186738⟩,
  ⟨3929922,4186641⟩,
  ⟨3929819,4186544⟩,
  ⟨3929717,4186447⟩,
  ⟨3929614,4186351⟩,
  ⟨3929512,4186254⟩,
  ⟨3929409,4186157⟩,
  ⟨3929307,4186061⟩,
  ⟨3929205,4185964⟩,
  ⟨3929102,4185867⟩,
  ⟨3929000,4185771⟩,
  ⟨3928898,4185674⟩
]

theorem screenA268900Block04672_04704 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04672 screenA268900Boundary04704 screenA268900Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4672 screenA268900Rows04672_04704 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04704_04736 : List CellEndpoint := [
  ⟨3928796,4185578⟩,
  ⟨3928693,4185481⟩,
  ⟨3928591,4185385⟩,
  ⟨3928489,4185288⟩,
  ⟨3928387,4185191⟩,
  ⟨3928285,4185095⟩,
  ⟨3928182,4184999⟩,
  ⟨3928080,4184902⟩,
  ⟨3927978,4184806⟩,
  ⟨3927876,4184709⟩,
  ⟨3927774,4184613⟩,
  ⟨3927672,4184516⟩,
  ⟨3927570,4184420⟩,
  ⟨3927468,4184324⟩,
  ⟨3927366,4184227⟩,
  ⟨3927264,4184131⟩,
  ⟨3927162,4184035⟩,
  ⟨3927060,4183939⟩,
  ⟨3926958,4183842⟩,
  ⟨3926856,4183746⟩,
  ⟨3926754,4183650⟩,
  ⟨3926653,4183554⟩,
  ⟨3926551,4183458⟩,
  ⟨3926449,4183361⟩,
  ⟨3926347,4183265⟩,
  ⟨3926245,4183169⟩,
  ⟨3926144,4183073⟩,
  ⟨3926042,4182977⟩,
  ⟨3925940,4182881⟩,
  ⟨3925838,4182785⟩,
  ⟨3925737,4182689⟩,
  ⟨3925635,4182593⟩
]

theorem screenA268900Block04704_04736 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04704 screenA268900Boundary04736 screenA268900Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4704 screenA268900Rows04704_04736 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04736_04768 : List CellEndpoint := [
  ⟨3925533,4182497⟩,
  ⟨3925432,4182401⟩,
  ⟨3925330,4182305⟩,
  ⟨3925229,4182209⟩,
  ⟨3925127,4182113⟩,
  ⟨3925026,4182017⟩,
  ⟨3924924,4181921⟩,
  ⟨3924823,4181825⟩,
  ⟨3924721,4181730⟩,
  ⟨3924620,4181634⟩,
  ⟨3924518,4181538⟩,
  ⟨3924417,4181442⟩,
  ⟨3924315,4181346⟩,
  ⟨3924214,4181251⟩,
  ⟨3924112,4181155⟩,
  ⟨3924011,4181059⟩,
  ⟨3923910,4180964⟩,
  ⟨3923808,4180868⟩,
  ⟨3923707,4180772⟩,
  ⟨3923606,4180677⟩,
  ⟨3923505,4180581⟩,
  ⟨3923403,4180485⟩,
  ⟨3923302,4180390⟩,
  ⟨3923201,4180294⟩,
  ⟨3923100,4180199⟩,
  ⟨3922999,4180103⟩,
  ⟨3922897,4180008⟩,
  ⟨3922796,4179912⟩,
  ⟨3922695,4179817⟩,
  ⟨3922594,4179721⟩,
  ⟨3922493,4179626⟩,
  ⟨3922392,4179530⟩
]

theorem screenA268900Block04736_04768 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04736 screenA268900Boundary04768 screenA268900Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4736 screenA268900Rows04736_04768 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04768_04800 : List CellEndpoint := [
  ⟨3922291,4179435⟩,
  ⟨3922190,4179339⟩,
  ⟨3922089,4179244⟩,
  ⟨3921988,4179149⟩,
  ⟨3921887,4179053⟩,
  ⟨3921786,4178958⟩,
  ⟨3921685,4178863⟩,
  ⟨3921584,4178768⟩,
  ⟨3921483,4178672⟩,
  ⟨3921382,4178577⟩,
  ⟨3921282,4178482⟩,
  ⟨3921181,4178387⟩,
  ⟨3921080,4178291⟩,
  ⟨3920979,4178196⟩,
  ⟨3920878,4178101⟩,
  ⟨3920778,4178006⟩,
  ⟨3920677,4177911⟩,
  ⟨3920576,4177816⟩,
  ⟨3920475,4177721⟩,
  ⟨3920375,4177626⟩,
  ⟨3920274,4177530⟩,
  ⟨3920173,4177435⟩,
  ⟨3920073,4177340⟩,
  ⟨3919972,4177245⟩,
  ⟨3919872,4177150⟩,
  ⟨3919771,4177055⟩,
  ⟨3919670,4176961⟩,
  ⟨3919570,4176866⟩,
  ⟨3919469,4176771⟩,
  ⟨3919369,4176676⟩,
  ⟨3919268,4176581⟩,
  ⟨3919168,4176486⟩
]

theorem screenA268900Block04768_04800 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04768 screenA268900Boundary04800 screenA268900Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4768 screenA268900Rows04768_04800 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04800_04832 : List CellEndpoint := [
  ⟨3919068,4176391⟩,
  ⟨3918967,4176296⟩,
  ⟨3918867,4176202⟩,
  ⟨3918766,4176107⟩,
  ⟨3918666,4176012⟩,
  ⟨3918566,4175917⟩,
  ⟨3918465,4175823⟩,
  ⟨3918365,4175728⟩,
  ⟨3918265,4175633⟩,
  ⟨3918164,4175539⟩,
  ⟨3918064,4175444⟩,
  ⟨3917964,4175349⟩,
  ⟨3917864,4175255⟩,
  ⟨3917763,4175160⟩,
  ⟨3917663,4175065⟩,
  ⟨3917563,4174971⟩,
  ⟨3917463,4174876⟩,
  ⟨3917363,4174782⟩,
  ⟨3917263,4174687⟩,
  ⟨3917163,4174593⟩,
  ⟨3917063,4174498⟩,
  ⟨3916963,4174404⟩,
  ⟨3916863,4174309⟩,
  ⟨3916763,4174215⟩,
  ⟨3916663,4174121⟩,
  ⟨3916563,4174026⟩,
  ⟨3916463,4173932⟩,
  ⟨3916363,4173837⟩,
  ⟨3916263,4173743⟩,
  ⟨3916163,4173649⟩,
  ⟨3916063,4173554⟩,
  ⟨3915963,4173460⟩
]

theorem screenA268900Block04800_04832 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04800 screenA268900Boundary04832 screenA268900Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4800 screenA268900Rows04800_04832 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04832_04864 : List CellEndpoint := [
  ⟨3915863,4173366⟩,
  ⟨3915763,4173272⟩,
  ⟨3915664,4173177⟩,
  ⟨3915564,4173083⟩,
  ⟨3915464,4172989⟩,
  ⟨3915364,4172895⟩,
  ⟨3915265,4172801⟩,
  ⟨3915165,4172707⟩,
  ⟨3915065,4172612⟩,
  ⟨3914965,4172518⟩,
  ⟨3914866,4172424⟩,
  ⟨3914766,4172330⟩,
  ⟨3914666,4172236⟩,
  ⟨3914567,4172142⟩,
  ⟨3914467,4172048⟩,
  ⟨3914368,4171954⟩,
  ⟨3914268,4171860⟩,
  ⟨3914169,4171766⟩,
  ⟨3914069,4171672⟩,
  ⟨3913970,4171578⟩,
  ⟨3913870,4171484⟩,
  ⟨3913771,4171390⟩,
  ⟨3913671,4171296⟩,
  ⟨3913572,4171203⟩,
  ⟨3913472,4171109⟩,
  ⟨3913373,4171015⟩,
  ⟨3913274,4170921⟩,
  ⟨3913174,4170827⟩,
  ⟨3913075,4170734⟩,
  ⟨3912976,4170640⟩,
  ⟨3912876,4170546⟩,
  ⟨3912777,4170452⟩
]

theorem screenA268900Block04832_04864 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04832 screenA268900Boundary04864 screenA268900Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4832 screenA268900Rows04832_04864 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04608_04672 : List CellEndpoint := screenA268900Rows04608_04640++screenA268900Rows04640_04672
theorem screenA268900Block04608_04672 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04608 screenA268900Boundary04672 screenA268900Rows04608_04672 :=
  screenA268900Block04608_04640.append screenA268900Block04640_04672

def screenA268900Rows04672_04736 : List CellEndpoint := screenA268900Rows04672_04704++screenA268900Rows04704_04736
theorem screenA268900Block04672_04736 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04672 screenA268900Boundary04736 screenA268900Rows04672_04736 :=
  screenA268900Block04672_04704.append screenA268900Block04704_04736

def screenA268900Rows04608_04736 : List CellEndpoint := screenA268900Rows04608_04672++screenA268900Rows04672_04736
theorem screenA268900Block04608_04736 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04608 screenA268900Boundary04736 screenA268900Rows04608_04736 :=
  screenA268900Block04608_04672.append screenA268900Block04672_04736

def screenA268900Rows04736_04800 : List CellEndpoint := screenA268900Rows04736_04768++screenA268900Rows04768_04800
theorem screenA268900Block04736_04800 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04736 screenA268900Boundary04800 screenA268900Rows04736_04800 :=
  screenA268900Block04736_04768.append screenA268900Block04768_04800

def screenA268900Rows04800_04864 : List CellEndpoint := screenA268900Rows04800_04832++screenA268900Rows04832_04864
theorem screenA268900Block04800_04864 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04800 screenA268900Boundary04864 screenA268900Rows04800_04864 :=
  screenA268900Block04800_04832.append screenA268900Block04832_04864

def screenA268900Rows04736_04864 : List CellEndpoint := screenA268900Rows04736_04800++screenA268900Rows04800_04864
theorem screenA268900Block04736_04864 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04736 screenA268900Boundary04864 screenA268900Rows04736_04864 :=
  screenA268900Block04736_04800.append screenA268900Block04800_04864

def screenA268900Rows04608_04864 : List CellEndpoint := screenA268900Rows04608_04736++screenA268900Rows04736_04864
theorem screenA268900Block04608_04864 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04608 screenA268900Boundary04864 screenA268900Rows04608_04864 :=
  screenA268900Block04608_04736.append screenA268900Block04736_04864

end V8.RealModel.ScreenGrid
