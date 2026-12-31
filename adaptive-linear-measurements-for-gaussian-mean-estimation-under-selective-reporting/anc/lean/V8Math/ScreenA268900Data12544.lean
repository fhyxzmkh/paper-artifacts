import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows12544_12576 : List CellEndpoint := [
  ⟨3423853,3716165⟩,
  ⟨3423808,3716124⟩,
  ⟨3423764,3716084⟩,
  ⟨3423719,3716044⟩,
  ⟨3423674,3716003⟩,
  ⟨3423629,3715963⟩,
  ⟨3423585,3715923⟩,
  ⟨3423540,3715882⟩,
  ⟨3423495,3715842⟩,
  ⟨3423450,3715802⟩,
  ⟨3423406,3715762⟩,
  ⟨3423361,3715721⟩,
  ⟨3423316,3715681⟩,
  ⟨3423271,3715641⟩,
  ⟨3423227,3715601⟩,
  ⟨3423182,3715560⟩,
  ⟨3423137,3715520⟩,
  ⟨3423093,3715480⟩,
  ⟨3423048,3715439⟩,
  ⟨3423003,3715399⟩,
  ⟨3422958,3715359⟩,
  ⟨3422914,3715319⟩,
  ⟨3422869,3715278⟩,
  ⟨3422824,3715238⟩,
  ⟨3422780,3715198⟩,
  ⟨3422735,3715158⟩,
  ⟨3422690,3715118⟩,
  ⟨3422646,3715077⟩,
  ⟨3422601,3715037⟩,
  ⟨3422556,3714997⟩,
  ⟨3422512,3714957⟩,
  ⟨3422467,3714916⟩
]

theorem screenA268900Block12544_12576 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12544 screenA268900Boundary12576 screenA268900Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12544 screenA268900Rows12544_12576 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12576_12608 : List CellEndpoint := [
  ⟨3422422,3714876⟩,
  ⟨3422378,3714836⟩,
  ⟨3422333,3714796⟩,
  ⟨3422288,3714756⟩,
  ⟨3422244,3714715⟩,
  ⟨3422199,3714675⟩,
  ⟨3422154,3714635⟩,
  ⟨3422110,3714595⟩,
  ⟨3422065,3714555⟩,
  ⟨3422020,3714514⟩,
  ⟨3421976,3714474⟩,
  ⟨3421931,3714434⟩,
  ⟨3421886,3714394⟩,
  ⟨3421842,3714354⟩,
  ⟨3421797,3714313⟩,
  ⟨3421753,3714273⟩,
  ⟨3421708,3714233⟩,
  ⟨3421663,3714193⟩,
  ⟨3421619,3714153⟩,
  ⟨3421574,3714113⟩,
  ⟨3421529,3714072⟩,
  ⟨3421485,3714032⟩,
  ⟨3421440,3713992⟩,
  ⟨3421396,3713952⟩,
  ⟨3421351,3713912⟩,
  ⟨3421306,3713872⟩,
  ⟨3421262,3713832⟩,
  ⟨3421217,3713791⟩,
  ⟨3421173,3713751⟩,
  ⟨3421128,3713711⟩,
  ⟨3421083,3713671⟩,
  ⟨3421039,3713631⟩
]

theorem screenA268900Block12576_12608 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12576 screenA268900Boundary12608 screenA268900Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12576 screenA268900Rows12576_12608 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12608_12640 : List CellEndpoint := [
  ⟨3420994,3713591⟩,
  ⟨3420950,3713551⟩,
  ⟨3420905,3713511⟩,
  ⟨3420860,3713470⟩,
  ⟨3420816,3713430⟩,
  ⟨3420771,3713390⟩,
  ⟨3420727,3713350⟩,
  ⟨3420682,3713310⟩,
  ⟨3420638,3713270⟩,
  ⟨3420593,3713230⟩,
  ⟨3420549,3713190⟩,
  ⟨3420504,3713150⟩,
  ⟨3420459,3713109⟩,
  ⟨3420415,3713069⟩,
  ⟨3420370,3713029⟩,
  ⟨3420326,3712989⟩,
  ⟨3420281,3712949⟩,
  ⟨3420237,3712909⟩,
  ⟨3420192,3712869⟩,
  ⟨3420148,3712829⟩,
  ⟨3420103,3712789⟩,
  ⟨3420059,3712749⟩,
  ⟨3420014,3712709⟩,
  ⟨3419970,3712669⟩,
  ⟨3419925,3712629⟩,
  ⟨3419880,3712588⟩,
  ⟨3419836,3712548⟩,
  ⟨3419791,3712508⟩,
  ⟨3419747,3712468⟩,
  ⟨3419702,3712428⟩,
  ⟨3419658,3712388⟩,
  ⟨3419613,3712348⟩
]

theorem screenA268900Block12608_12640 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12608 screenA268900Boundary12640 screenA268900Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12608 screenA268900Rows12608_12640 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12640_12672 : List CellEndpoint := [
  ⟨3419569,3712308⟩,
  ⟨3419524,3712268⟩,
  ⟨3419480,3712228⟩,
  ⟨3419436,3712188⟩,
  ⟨3419391,3712148⟩,
  ⟨3419347,3712108⟩,
  ⟨3419302,3712068⟩,
  ⟨3419258,3712028⟩,
  ⟨3419213,3711988⟩,
  ⟨3419169,3711948⟩,
  ⟨3419124,3711908⟩,
  ⟨3419080,3711868⟩,
  ⟨3419035,3711828⟩,
  ⟨3418991,3711788⟩,
  ⟨3418946,3711748⟩,
  ⟨3418902,3711708⟩,
  ⟨3418857,3711668⟩,
  ⟨3418813,3711628⟩,
  ⟨3418769,3711588⟩,
  ⟨3418724,3711548⟩,
  ⟨3418680,3711508⟩,
  ⟨3418635,3711468⟩,
  ⟨3418591,3711428⟩,
  ⟨3418546,3711388⟩,
  ⟨3418502,3711348⟩,
  ⟨3418458,3711308⟩,
  ⟨3418413,3711268⟩,
  ⟨3418369,3711228⟩,
  ⟨3418324,3711188⟩,
  ⟨3418280,3711148⟩,
  ⟨3418235,3711108⟩,
  ⟨3418191,3711068⟩
]

theorem screenA268900Block12640_12672 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12640 screenA268900Boundary12672 screenA268900Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12640 screenA268900Rows12640_12672 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12672_12704 : List CellEndpoint := [
  ⟨3418147,3711028⟩,
  ⟨3418102,3710988⟩,
  ⟨3418058,3710949⟩,
  ⟨3418013,3710909⟩,
  ⟨3417969,3710869⟩,
  ⟨3417925,3710829⟩,
  ⟨3417880,3710789⟩,
  ⟨3417836,3710749⟩,
  ⟨3417792,3710709⟩,
  ⟨3417747,3710669⟩,
  ⟨3417703,3710629⟩,
  ⟨3417658,3710589⟩,
  ⟨3417614,3710549⟩,
  ⟨3417570,3710509⟩,
  ⟨3417525,3710469⟩,
  ⟨3417481,3710430⟩,
  ⟨3417437,3710390⟩,
  ⟨3417392,3710350⟩,
  ⟨3417348,3710310⟩,
  ⟨3417303,3710270⟩,
  ⟨3417259,3710230⟩,
  ⟨3417215,3710190⟩,
  ⟨3417170,3710150⟩,
  ⟨3417126,3710110⟩,
  ⟨3417082,3710070⟩,
  ⟨3417037,3710031⟩,
  ⟨3416993,3709991⟩,
  ⟨3416949,3709951⟩,
  ⟨3416904,3709911⟩,
  ⟨3416860,3709871⟩,
  ⟨3416816,3709831⟩,
  ⟨3416771,3709791⟩
]

theorem screenA268900Block12672_12704 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12672 screenA268900Boundary12704 screenA268900Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12672 screenA268900Rows12672_12704 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12704_12736 : List CellEndpoint := [
  ⟨3416727,3709752⟩,
  ⟨3416683,3709712⟩,
  ⟨3416638,3709672⟩,
  ⟨3416594,3709632⟩,
  ⟨3416550,3709592⟩,
  ⟨3416505,3709552⟩,
  ⟨3416461,3709512⟩,
  ⟨3416417,3709473⟩,
  ⟨3416372,3709433⟩,
  ⟨3416328,3709393⟩,
  ⟨3416284,3709353⟩,
  ⟨3416240,3709313⟩,
  ⟨3416195,3709273⟩,
  ⟨3416151,3709234⟩,
  ⟨3416107,3709194⟩,
  ⟨3416062,3709154⟩,
  ⟨3416018,3709114⟩,
  ⟨3415974,3709074⟩,
  ⟨3415930,3709035⟩,
  ⟨3415885,3708995⟩,
  ⟨3415841,3708955⟩,
  ⟨3415797,3708915⟩,
  ⟨3415752,3708875⟩,
  ⟨3415708,3708836⟩,
  ⟨3415664,3708796⟩,
  ⟨3415620,3708756⟩,
  ⟨3415575,3708716⟩,
  ⟨3415531,3708676⟩,
  ⟨3415487,3708637⟩,
  ⟨3415443,3708597⟩,
  ⟨3415398,3708557⟩,
  ⟨3415354,3708517⟩
]

theorem screenA268900Block12704_12736 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12704 screenA268900Boundary12736 screenA268900Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12704 screenA268900Rows12704_12736 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12736_12768 : List CellEndpoint := [
  ⟨3415310,3708477⟩,
  ⟨3415266,3708438⟩,
  ⟨3415221,3708398⟩,
  ⟨3415177,3708358⟩,
  ⟨3415133,3708318⟩,
  ⟨3415089,3708279⟩,
  ⟨3415045,3708239⟩,
  ⟨3415000,3708199⟩,
  ⟨3414956,3708159⟩,
  ⟨3414912,3708120⟩,
  ⟨3414868,3708080⟩,
  ⟨3414823,3708040⟩,
  ⟨3414779,3708000⟩,
  ⟨3414735,3707961⟩,
  ⟨3414691,3707921⟩,
  ⟨3414647,3707881⟩,
  ⟨3414602,3707841⟩,
  ⟨3414558,3707802⟩,
  ⟨3414514,3707762⟩,
  ⟨3414470,3707722⟩,
  ⟨3414426,3707683⟩,
  ⟨3414382,3707643⟩,
  ⟨3414337,3707603⟩,
  ⟨3414293,3707563⟩,
  ⟨3414249,3707524⟩,
  ⟨3414205,3707484⟩,
  ⟨3414161,3707444⟩,
  ⟨3414117,3707405⟩,
  ⟨3414072,3707365⟩,
  ⟨3414028,3707325⟩,
  ⟨3413984,3707286⟩,
  ⟨3413940,3707246⟩
]

theorem screenA268900Block12736_12768 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12736 screenA268900Boundary12768 screenA268900Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12736 screenA268900Rows12736_12768 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12768_12800 : List CellEndpoint := [
  ⟨3413896,3707206⟩,
  ⟨3413852,3707167⟩,
  ⟨3413807,3707127⟩,
  ⟨3413763,3707087⟩,
  ⟨3413719,3707047⟩,
  ⟨3413675,3707008⟩,
  ⟨3413631,3706968⟩,
  ⟨3413587,3706928⟩,
  ⟨3413543,3706889⟩,
  ⟨3413499,3706849⟩,
  ⟨3413454,3706809⟩,
  ⟨3413410,3706770⟩,
  ⟨3413366,3706730⟩,
  ⟨3413322,3706691⟩,
  ⟨3413278,3706651⟩,
  ⟨3413234,3706611⟩,
  ⟨3413190,3706572⟩,
  ⟨3413146,3706532⟩,
  ⟨3413102,3706492⟩,
  ⟨3413057,3706453⟩,
  ⟨3413013,3706413⟩,
  ⟨3412969,3706373⟩,
  ⟨3412925,3706334⟩,
  ⟨3412881,3706294⟩,
  ⟨3412837,3706255⟩,
  ⟨3412793,3706215⟩,
  ⟨3412749,3706175⟩,
  ⟨3412705,3706136⟩,
  ⟨3412661,3706096⟩,
  ⟨3412617,3706057⟩,
  ⟨3412573,3706017⟩,
  ⟨3412528,3705977⟩
]

theorem screenA268900Block12768_12800 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12768 screenA268900Boundary12800 screenA268900Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 12768 screenA268900Rows12768_12800 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows12544_12608 : List CellEndpoint := screenA268900Rows12544_12576++screenA268900Rows12576_12608
theorem screenA268900Block12544_12608 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12544 screenA268900Boundary12608 screenA268900Rows12544_12608 :=
  screenA268900Block12544_12576.append screenA268900Block12576_12608

def screenA268900Rows12608_12672 : List CellEndpoint := screenA268900Rows12608_12640++screenA268900Rows12640_12672
theorem screenA268900Block12608_12672 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12608 screenA268900Boundary12672 screenA268900Rows12608_12672 :=
  screenA268900Block12608_12640.append screenA268900Block12640_12672

def screenA268900Rows12544_12672 : List CellEndpoint := screenA268900Rows12544_12608++screenA268900Rows12608_12672
theorem screenA268900Block12544_12672 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12544 screenA268900Boundary12672 screenA268900Rows12544_12672 :=
  screenA268900Block12544_12608.append screenA268900Block12608_12672

def screenA268900Rows12672_12736 : List CellEndpoint := screenA268900Rows12672_12704++screenA268900Rows12704_12736
theorem screenA268900Block12672_12736 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12672 screenA268900Boundary12736 screenA268900Rows12672_12736 :=
  screenA268900Block12672_12704.append screenA268900Block12704_12736

def screenA268900Rows12736_12800 : List CellEndpoint := screenA268900Rows12736_12768++screenA268900Rows12768_12800
theorem screenA268900Block12736_12800 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12736 screenA268900Boundary12800 screenA268900Rows12736_12800 :=
  screenA268900Block12736_12768.append screenA268900Block12768_12800

def screenA268900Rows12672_12800 : List CellEndpoint := screenA268900Rows12672_12736++screenA268900Rows12736_12800
theorem screenA268900Block12672_12800 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12672 screenA268900Boundary12800 screenA268900Rows12672_12800 :=
  screenA268900Block12672_12736.append screenA268900Block12736_12800

def screenA268900Rows12544_12800 : List CellEndpoint := screenA268900Rows12544_12672++screenA268900Rows12672_12800
theorem screenA268900Block12544_12800 : GridCertificateBlock screenA268900Parameters screenA268900Boundary12544 screenA268900Boundary12800 screenA268900Rows12544_12800 :=
  screenA268900Block12544_12672.append screenA268900Block12672_12800

end V8.RealModel.ScreenGrid
