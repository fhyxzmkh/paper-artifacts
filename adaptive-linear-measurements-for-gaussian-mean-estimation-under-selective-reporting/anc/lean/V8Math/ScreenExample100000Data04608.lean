import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows04608_04640 : List CellEndpoint := [
  ⟨3680774,3952129⟩,
  ⟨3680664,3952025⟩,
  ⟨3680553,3951921⟩,
  ⟨3680442,3951818⟩,
  ⟨3680332,3951714⟩,
  ⟨3680221,3951610⟩,
  ⟨3680110,3951506⟩,
  ⟨3680000,3951403⟩,
  ⟨3679889,3951299⟩,
  ⟨3679779,3951195⟩,
  ⟨3679668,3951092⟩,
  ⟨3679558,3950988⟩,
  ⟨3679447,3950885⟩,
  ⟨3679337,3950781⟩,
  ⟨3679226,3950677⟩,
  ⟨3679116,3950574⟩,
  ⟨3679006,3950470⟩,
  ⟨3678895,3950367⟩,
  ⟨3678785,3950263⟩,
  ⟨3678675,3950160⟩,
  ⟨3678564,3950056⟩,
  ⟨3678454,3949953⟩,
  ⟨3678344,3949850⟩,
  ⟨3678234,3949746⟩,
  ⟨3678123,3949643⟩,
  ⟨3678013,3949539⟩,
  ⟨3677903,3949436⟩,
  ⟨3677793,3949333⟩,
  ⟨3677683,3949230⟩,
  ⟨3677572,3949126⟩,
  ⟨3677462,3949023⟩,
  ⟨3677352,3948920⟩
]

theorem screenExample100000Block04608_04640 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04608 screenExample100000Boundary04640 screenExample100000Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4608 screenExample100000Rows04608_04640 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04640_04672 : List CellEndpoint := [
  ⟨3677242,3948817⟩,
  ⟨3677132,3948713⟩,
  ⟨3677022,3948610⟩,
  ⟨3676912,3948507⟩,
  ⟨3676802,3948404⟩,
  ⟨3676692,3948301⟩,
  ⟨3676582,3948198⟩,
  ⟨3676472,3948095⟩,
  ⟨3676363,3947992⟩,
  ⟨3676253,3947889⟩,
  ⟨3676143,3947786⟩,
  ⟨3676033,3947683⟩,
  ⟨3675923,3947580⟩,
  ⟨3675813,3947477⟩,
  ⟨3675704,3947374⟩,
  ⟨3675594,3947271⟩,
  ⟨3675484,3947168⟩,
  ⟨3675374,3947065⟩,
  ⟨3675265,3946962⟩,
  ⟨3675155,3946859⟩,
  ⟨3675045,3946757⟩,
  ⟨3674936,3946654⟩,
  ⟨3674826,3946551⟩,
  ⟨3674717,3946448⟩,
  ⟨3674607,3946346⟩,
  ⟨3674498,3946243⟩,
  ⟨3674388,3946140⟩,
  ⟨3674279,3946037⟩,
  ⟨3674169,3945935⟩,
  ⟨3674060,3945832⟩,
  ⟨3673950,3945730⟩,
  ⟨3673841,3945627⟩
]

theorem screenExample100000Block04640_04672 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04640 screenExample100000Boundary04672 screenExample100000Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4640 screenExample100000Rows04640_04672 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04672_04704 : List CellEndpoint := [
  ⟨3673731,3945524⟩,
  ⟨3673622,3945422⟩,
  ⟨3673513,3945319⟩,
  ⟨3673403,3945217⟩,
  ⟨3673294,3945114⟩,
  ⟨3673185,3945012⟩,
  ⟨3673075,3944909⟩,
  ⟨3672966,3944807⟩,
  ⟨3672857,3944705⟩,
  ⟨3672748,3944602⟩,
  ⟨3672639,3944500⟩,
  ⟨3672529,3944397⟩,
  ⟨3672420,3944295⟩,
  ⟨3672311,3944193⟩,
  ⟨3672202,3944090⟩,
  ⟨3672093,3943988⟩,
  ⟨3671984,3943886⟩,
  ⟨3671875,3943784⟩,
  ⟨3671766,3943681⟩,
  ⟨3671657,3943579⟩,
  ⟨3671548,3943477⟩,
  ⟨3671439,3943375⟩,
  ⟨3671330,3943273⟩,
  ⟨3671221,3943171⟩,
  ⟨3671112,3943068⟩,
  ⟨3671003,3942966⟩,
  ⟨3670894,3942864⟩,
  ⟨3670785,3942762⟩,
  ⟨3670677,3942660⟩,
  ⟨3670568,3942558⟩,
  ⟨3670459,3942456⟩,
  ⟨3670350,3942354⟩
]

theorem screenExample100000Block04672_04704 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04672 screenExample100000Boundary04704 screenExample100000Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4672 screenExample100000Rows04672_04704 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04704_04736 : List CellEndpoint := [
  ⟨3670241,3942252⟩,
  ⟨3670133,3942150⟩,
  ⟨3670024,3942048⟩,
  ⟨3669915,3941947⟩,
  ⟨3669807,3941845⟩,
  ⟨3669698,3941743⟩,
  ⟨3669589,3941641⟩,
  ⟨3669481,3941539⟩,
  ⟨3669372,3941437⟩,
  ⟨3669264,3941336⟩,
  ⟨3669155,3941234⟩,
  ⟨3669046,3941132⟩,
  ⟨3668938,3941030⟩,
  ⟨3668829,3940929⟩,
  ⟨3668721,3940827⟩,
  ⟨3668613,3940725⟩,
  ⟨3668504,3940624⟩,
  ⟨3668396,3940522⟩,
  ⟨3668287,3940420⟩,
  ⟨3668179,3940319⟩,
  ⟨3668071,3940217⟩,
  ⟨3667962,3940116⟩,
  ⟨3667854,3940014⟩,
  ⟨3667746,3939913⟩,
  ⟨3667637,3939811⟩,
  ⟨3667529,3939710⟩,
  ⟨3667421,3939608⟩,
  ⟨3667313,3939507⟩,
  ⟨3667205,3939405⟩,
  ⟨3667096,3939304⟩,
  ⟨3666988,3939203⟩,
  ⟨3666880,3939101⟩
]

theorem screenExample100000Block04704_04736 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04704 screenExample100000Boundary04736 screenExample100000Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4704 screenExample100000Rows04704_04736 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04736_04768 : List CellEndpoint := [
  ⟨3666772,3939000⟩,
  ⟨3666664,3938899⟩,
  ⟨3666556,3938797⟩,
  ⟨3666448,3938696⟩,
  ⟨3666340,3938595⟩,
  ⟨3666232,3938493⟩,
  ⟨3666124,3938392⟩,
  ⟨3666016,3938291⟩,
  ⟨3665908,3938190⟩,
  ⟨3665800,3938089⟩,
  ⟨3665692,3937987⟩,
  ⟨3665584,3937886⟩,
  ⟨3665476,3937785⟩,
  ⟨3665368,3937684⟩,
  ⟨3665261,3937583⟩,
  ⟨3665153,3937482⟩,
  ⟨3665045,3937381⟩,
  ⟨3664937,3937280⟩,
  ⟨3664829,3937179⟩,
  ⟨3664722,3937078⟩,
  ⟨3664614,3936977⟩,
  ⟨3664506,3936876⟩,
  ⟨3664399,3936775⟩,
  ⟨3664291,3936674⟩,
  ⟨3664183,3936573⟩,
  ⟨3664076,3936472⟩,
  ⟨3663968,3936372⟩,
  ⟨3663861,3936271⟩,
  ⟨3663753,3936170⟩,
  ⟨3663645,3936069⟩,
  ⟨3663538,3935968⟩,
  ⟨3663430,3935868⟩
]

theorem screenExample100000Block04736_04768 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04736 screenExample100000Boundary04768 screenExample100000Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4736 screenExample100000Rows04736_04768 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04768_04800 : List CellEndpoint := [
  ⟨3663323,3935767⟩,
  ⟨3663215,3935666⟩,
  ⟨3663108,3935566⟩,
  ⟨3663001,3935465⟩,
  ⟨3662893,3935364⟩,
  ⟨3662786,3935264⟩,
  ⟨3662678,3935163⟩,
  ⟨3662571,3935062⟩,
  ⟨3662464,3934962⟩,
  ⟨3662357,3934861⟩,
  ⟨3662249,3934761⟩,
  ⟨3662142,3934660⟩,
  ⟨3662035,3934560⟩,
  ⟨3661928,3934459⟩,
  ⟨3661820,3934359⟩,
  ⟨3661713,3934258⟩,
  ⟨3661606,3934158⟩,
  ⟨3661499,3934057⟩,
  ⟨3661392,3933957⟩,
  ⟨3661285,3933857⟩,
  ⟨3661178,3933756⟩,
  ⟨3661070,3933656⟩,
  ⟨3660963,3933556⟩,
  ⟨3660856,3933455⟩,
  ⟨3660749,3933355⟩,
  ⟨3660642,3933255⟩,
  ⟨3660535,3933154⟩,
  ⟨3660428,3933054⟩,
  ⟨3660321,3932954⟩,
  ⟨3660215,3932854⟩,
  ⟨3660108,3932754⟩,
  ⟨3660001,3932653⟩
]

theorem screenExample100000Block04768_04800 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04768 screenExample100000Boundary04800 screenExample100000Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4768 screenExample100000Rows04768_04800 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04800_04832 : List CellEndpoint := [
  ⟨3659894,3932553⟩,
  ⟨3659787,3932453⟩,
  ⟨3659680,3932353⟩,
  ⟨3659574,3932253⟩,
  ⟨3659467,3932153⟩,
  ⟨3659360,3932053⟩,
  ⟨3659253,3931953⟩,
  ⟨3659147,3931853⟩,
  ⟨3659040,3931753⟩,
  ⟨3658933,3931653⟩,
  ⟨3658826,3931553⟩,
  ⟨3658720,3931453⟩,
  ⟨3658613,3931353⟩,
  ⟨3658507,3931253⟩,
  ⟨3658400,3931153⟩,
  ⟨3658293,3931053⟩,
  ⟨3658187,3930954⟩,
  ⟨3658080,3930854⟩,
  ⟨3657974,3930754⟩,
  ⟨3657867,3930654⟩,
  ⟨3657761,3930554⟩,
  ⟨3657654,3930455⟩,
  ⟨3657548,3930355⟩,
  ⟨3657442,3930255⟩,
  ⟨3657335,3930156⟩,
  ⟨3657229,3930056⟩,
  ⟨3657122,3929956⟩,
  ⟨3657016,3929857⟩,
  ⟨3656910,3929757⟩,
  ⟨3656804,3929657⟩,
  ⟨3656697,3929558⟩,
  ⟨3656591,3929458⟩
]

theorem screenExample100000Block04800_04832 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04800 screenExample100000Boundary04832 screenExample100000Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4800 screenExample100000Rows04800_04832 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04832_04864 : List CellEndpoint := [
  ⟨3656485,3929359⟩,
  ⟨3656379,3929259⟩,
  ⟨3656272,3929160⟩,
  ⟨3656166,3929060⟩,
  ⟨3656060,3928961⟩,
  ⟨3655954,3928861⟩,
  ⟨3655848,3928762⟩,
  ⟨3655742,3928662⟩,
  ⟨3655636,3928563⟩,
  ⟨3655529,3928464⟩,
  ⟨3655423,3928364⟩,
  ⟨3655317,3928265⟩,
  ⟨3655211,3928166⟩,
  ⟨3655105,3928066⟩,
  ⟨3654999,3927967⟩,
  ⟨3654894,3927868⟩,
  ⟨3654788,3927768⟩,
  ⟨3654682,3927669⟩,
  ⟨3654576,3927570⟩,
  ⟨3654470,3927471⟩,
  ⟨3654364,3927372⟩,
  ⟨3654258,3927272⟩,
  ⟨3654152,3927173⟩,
  ⟨3654047,3927074⟩,
  ⟨3653941,3926975⟩,
  ⟨3653835,3926876⟩,
  ⟨3653729,3926777⟩,
  ⟨3653624,3926678⟩,
  ⟨3653518,3926579⟩,
  ⟨3653412,3926480⟩,
  ⟨3653307,3926381⟩,
  ⟨3653201,3926282⟩
]

theorem screenExample100000Block04832_04864 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04832 screenExample100000Boundary04864 screenExample100000Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4832 screenExample100000Rows04832_04864 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04608_04672 : List CellEndpoint := screenExample100000Rows04608_04640++screenExample100000Rows04640_04672
theorem screenExample100000Block04608_04672 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04608 screenExample100000Boundary04672 screenExample100000Rows04608_04672 :=
  screenExample100000Block04608_04640.append screenExample100000Block04640_04672

def screenExample100000Rows04672_04736 : List CellEndpoint := screenExample100000Rows04672_04704++screenExample100000Rows04704_04736
theorem screenExample100000Block04672_04736 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04672 screenExample100000Boundary04736 screenExample100000Rows04672_04736 :=
  screenExample100000Block04672_04704.append screenExample100000Block04704_04736

def screenExample100000Rows04608_04736 : List CellEndpoint := screenExample100000Rows04608_04672++screenExample100000Rows04672_04736
theorem screenExample100000Block04608_04736 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04608 screenExample100000Boundary04736 screenExample100000Rows04608_04736 :=
  screenExample100000Block04608_04672.append screenExample100000Block04672_04736

def screenExample100000Rows04736_04800 : List CellEndpoint := screenExample100000Rows04736_04768++screenExample100000Rows04768_04800
theorem screenExample100000Block04736_04800 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04736 screenExample100000Boundary04800 screenExample100000Rows04736_04800 :=
  screenExample100000Block04736_04768.append screenExample100000Block04768_04800

def screenExample100000Rows04800_04864 : List CellEndpoint := screenExample100000Rows04800_04832++screenExample100000Rows04832_04864
theorem screenExample100000Block04800_04864 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04800 screenExample100000Boundary04864 screenExample100000Rows04800_04864 :=
  screenExample100000Block04800_04832.append screenExample100000Block04832_04864

def screenExample100000Rows04736_04864 : List CellEndpoint := screenExample100000Rows04736_04800++screenExample100000Rows04800_04864
theorem screenExample100000Block04736_04864 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04736 screenExample100000Boundary04864 screenExample100000Rows04736_04864 :=
  screenExample100000Block04736_04800.append screenExample100000Block04800_04864

def screenExample100000Rows04608_04864 : List CellEndpoint := screenExample100000Rows04608_04736++screenExample100000Rows04736_04864
theorem screenExample100000Block04608_04864 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04608 screenExample100000Boundary04864 screenExample100000Rows04608_04864 :=
  screenExample100000Block04608_04736.append screenExample100000Block04736_04864

end V8.RealModel.ScreenGrid
