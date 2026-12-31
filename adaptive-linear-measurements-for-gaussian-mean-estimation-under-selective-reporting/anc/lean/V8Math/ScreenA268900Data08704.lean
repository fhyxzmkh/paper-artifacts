import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows08704_08736 : List CellEndpoint := [
  ⟨3621331,3897014⟩,
  ⟨3621271,3896958⟩,
  ⟨3621211,3896902⟩,
  ⟨3621151,3896847⟩,
  ⟨3621091,3896791⟩,
  ⟨3621032,3896736⟩,
  ⟨3620972,3896680⟩,
  ⟨3620912,3896624⟩,
  ⟨3620852,3896569⟩,
  ⟨3620792,3896513⟩,
  ⟨3620732,3896457⟩,
  ⟨3620672,3896402⟩,
  ⟨3620612,3896346⟩,
  ⟨3620552,3896291⟩,
  ⟨3620493,3896235⟩,
  ⟨3620433,3896179⟩,
  ⟨3620373,3896124⟩,
  ⟨3620313,3896068⟩,
  ⟨3620253,3896013⟩,
  ⟨3620193,3895957⟩,
  ⟨3620133,3895902⟩,
  ⟨3620074,3895846⟩,
  ⟨3620014,3895790⟩,
  ⟨3619954,3895735⟩,
  ⟨3619894,3895679⟩,
  ⟨3619834,3895624⟩,
  ⟨3619775,3895568⟩,
  ⟨3619715,3895513⟩,
  ⟨3619655,3895457⟩,
  ⟨3619595,3895402⟩,
  ⟨3619535,3895346⟩,
  ⟨3619476,3895291⟩
]

theorem screenA268900Block08704_08736 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08704 screenA268900Boundary08736 screenA268900Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8704 screenA268900Rows08704_08736 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08736_08768 : List CellEndpoint := [
  ⟨3619416,3895235⟩,
  ⟨3619356,3895180⟩,
  ⟨3619296,3895124⟩,
  ⟨3619237,3895069⟩,
  ⟨3619177,3895013⟩,
  ⟨3619117,3894958⟩,
  ⟨3619057,3894902⟩,
  ⟨3618998,3894847⟩,
  ⟨3618938,3894792⟩,
  ⟨3618878,3894736⟩,
  ⟨3618819,3894681⟩,
  ⟨3618759,3894625⟩,
  ⟨3618699,3894570⟩,
  ⟨3618640,3894514⟩,
  ⟨3618580,3894459⟩,
  ⟨3618520,3894404⟩,
  ⟨3618460,3894348⟩,
  ⟨3618401,3894293⟩,
  ⟨3618341,3894237⟩,
  ⟨3618281,3894182⟩,
  ⟨3618222,3894127⟩,
  ⟨3618162,3894071⟩,
  ⟨3618103,3894016⟩,
  ⟨3618043,3893961⟩,
  ⟨3617983,3893905⟩,
  ⟨3617924,3893850⟩,
  ⟨3617864,3893794⟩,
  ⟨3617804,3893739⟩,
  ⟨3617745,3893684⟩,
  ⟨3617685,3893628⟩,
  ⟨3617626,3893573⟩,
  ⟨3617566,3893518⟩
]

theorem screenA268900Block08736_08768 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08736 screenA268900Boundary08768 screenA268900Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8736 screenA268900Rows08736_08768 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08768_08800 : List CellEndpoint := [
  ⟨3617506,3893463⟩,
  ⟨3617447,3893407⟩,
  ⟨3617387,3893352⟩,
  ⟨3617328,3893297⟩,
  ⟨3617268,3893241⟩,
  ⟨3617209,3893186⟩,
  ⟨3617149,3893131⟩,
  ⟨3617090,3893075⟩,
  ⟨3617030,3893020⟩,
  ⟨3616970,3892965⟩,
  ⟨3616911,3892910⟩,
  ⟨3616851,3892854⟩,
  ⟨3616792,3892799⟩,
  ⟨3616732,3892744⟩,
  ⟨3616673,3892689⟩,
  ⟨3616613,3892634⟩,
  ⟨3616554,3892578⟩,
  ⟨3616494,3892523⟩,
  ⟨3616435,3892468⟩,
  ⟨3616375,3892413⟩,
  ⟨3616316,3892357⟩,
  ⟨3616257,3892302⟩,
  ⟨3616197,3892247⟩,
  ⟨3616138,3892192⟩,
  ⟨3616078,3892137⟩,
  ⟨3616019,3892082⟩,
  ⟨3615959,3892026⟩,
  ⟨3615900,3891971⟩,
  ⟨3615840,3891916⟩,
  ⟨3615781,3891861⟩,
  ⟨3615722,3891806⟩,
  ⟨3615662,3891751⟩
]

theorem screenA268900Block08768_08800 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08768 screenA268900Boundary08800 screenA268900Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8768 screenA268900Rows08768_08800 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08800_08832 : List CellEndpoint := [
  ⟨3615603,3891695⟩,
  ⟨3615543,3891640⟩,
  ⟨3615484,3891585⟩,
  ⟨3615425,3891530⟩,
  ⟨3615365,3891475⟩,
  ⟨3615306,3891420⟩,
  ⟨3615246,3891365⟩,
  ⟨3615187,3891310⟩,
  ⟨3615128,3891255⟩,
  ⟨3615068,3891200⟩,
  ⟨3615009,3891144⟩,
  ⟨3614950,3891089⟩,
  ⟨3614890,3891034⟩,
  ⟨3614831,3890979⟩,
  ⟨3614772,3890924⟩,
  ⟨3614712,3890869⟩,
  ⟨3614653,3890814⟩,
  ⟨3614594,3890759⟩,
  ⟨3614535,3890704⟩,
  ⟨3614475,3890649⟩,
  ⟨3614416,3890594⟩,
  ⟨3614357,3890539⟩,
  ⟨3614297,3890484⟩,
  ⟨3614238,3890429⟩,
  ⟨3614179,3890374⟩,
  ⟨3614120,3890319⟩,
  ⟨3614060,3890264⟩,
  ⟨3614001,3890209⟩,
  ⟨3613942,3890154⟩,
  ⟨3613883,3890099⟩,
  ⟨3613823,3890044⟩,
  ⟨3613764,3889989⟩
]

theorem screenA268900Block08800_08832 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08800 screenA268900Boundary08832 screenA268900Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8800 screenA268900Rows08800_08832 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08832_08864 : List CellEndpoint := [
  ⟨3613705,3889934⟩,
  ⟨3613646,3889879⟩,
  ⟨3613586,3889824⟩,
  ⟨3613527,3889769⟩,
  ⟨3613468,3889714⟩,
  ⟨3613409,3889659⟩,
  ⟨3613350,3889605⟩,
  ⟨3613290,3889550⟩,
  ⟨3613231,3889495⟩,
  ⟨3613172,3889440⟩,
  ⟨3613113,3889385⟩,
  ⟨3613054,3889330⟩,
  ⟨3612995,3889275⟩,
  ⟨3612935,3889220⟩,
  ⟨3612876,3889165⟩,
  ⟨3612817,3889110⟩,
  ⟨3612758,3889056⟩,
  ⟨3612699,3889001⟩,
  ⟨3612640,3888946⟩,
  ⟨3612581,3888891⟩,
  ⟨3612522,3888836⟩,
  ⟨3612462,3888781⟩,
  ⟨3612403,3888727⟩,
  ⟨3612344,3888672⟩,
  ⟨3612285,3888617⟩,
  ⟨3612226,3888562⟩,
  ⟨3612167,3888507⟩,
  ⟨3612108,3888452⟩,
  ⟨3612049,3888398⟩,
  ⟨3611990,3888343⟩,
  ⟨3611931,3888288⟩,
  ⟨3611872,3888233⟩
]

theorem screenA268900Block08832_08864 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08832 screenA268900Boundary08864 screenA268900Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8832 screenA268900Rows08832_08864 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08864_08896 : List CellEndpoint := [
  ⟨3611813,3888178⟩,
  ⟨3611754,3888124⟩,
  ⟨3611695,3888069⟩,
  ⟨3611635,3888014⟩,
  ⟨3611576,3887959⟩,
  ⟨3611517,3887905⟩,
  ⟨3611458,3887850⟩,
  ⟨3611399,3887795⟩,
  ⟨3611340,3887740⟩,
  ⟨3611281,3887686⟩,
  ⟨3611222,3887631⟩,
  ⟨3611163,3887576⟩,
  ⟨3611104,3887522⟩,
  ⟨3611045,3887467⟩,
  ⟨3610986,3887412⟩,
  ⟨3610928,3887357⟩,
  ⟨3610869,3887303⟩,
  ⟨3610810,3887248⟩,
  ⟨3610751,3887193⟩,
  ⟨3610692,3887139⟩,
  ⟨3610633,3887084⟩,
  ⟨3610574,3887029⟩,
  ⟨3610515,3886975⟩,
  ⟨3610456,3886920⟩,
  ⟨3610397,3886865⟩,
  ⟨3610338,3886811⟩,
  ⟨3610279,3886756⟩,
  ⟨3610220,3886702⟩,
  ⟨3610161,3886647⟩,
  ⟨3610103,3886592⟩,
  ⟨3610044,3886538⟩,
  ⟨3609985,3886483⟩
]

theorem screenA268900Block08864_08896 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08864 screenA268900Boundary08896 screenA268900Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8864 screenA268900Rows08864_08896 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08896_08928 : List CellEndpoint := [
  ⟨3609926,3886428⟩,
  ⟨3609867,3886374⟩,
  ⟨3609808,3886319⟩,
  ⟨3609749,3886265⟩,
  ⟨3609690,3886210⟩,
  ⟨3609632,3886155⟩,
  ⟨3609573,3886101⟩,
  ⟨3609514,3886046⟩,
  ⟨3609455,3885992⟩,
  ⟨3609396,3885937⟩,
  ⟨3609338,3885883⟩,
  ⟨3609279,3885828⟩,
  ⟨3609220,3885774⟩,
  ⟨3609161,3885719⟩,
  ⟨3609102,3885665⟩,
  ⟨3609044,3885610⟩,
  ⟨3608985,3885556⟩,
  ⟨3608926,3885501⟩,
  ⟨3608867,3885446⟩,
  ⟨3608808,3885392⟩,
  ⟨3608750,3885337⟩,
  ⟨3608691,3885283⟩,
  ⟨3608632,3885229⟩,
  ⟨3608573,3885174⟩,
  ⟨3608515,3885120⟩,
  ⟨3608456,3885065⟩,
  ⟨3608397,3885011⟩,
  ⟨3608338,3884956⟩,
  ⟨3608280,3884902⟩,
  ⟨3608221,3884847⟩,
  ⟨3608162,3884793⟩,
  ⟨3608104,3884738⟩
]

theorem screenA268900Block08896_08928 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08896 screenA268900Boundary08928 screenA268900Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8896 screenA268900Rows08896_08928 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08928_08960 : List CellEndpoint := [
  ⟨3608045,3884684⟩,
  ⟨3607986,3884630⟩,
  ⟨3607928,3884575⟩,
  ⟨3607869,3884521⟩,
  ⟨3607810,3884466⟩,
  ⟨3607752,3884412⟩,
  ⟨3607693,3884357⟩,
  ⟨3607634,3884303⟩,
  ⟨3607576,3884249⟩,
  ⟨3607517,3884194⟩,
  ⟨3607458,3884140⟩,
  ⟨3607400,3884086⟩,
  ⟨3607341,3884031⟩,
  ⟨3607282,3883977⟩,
  ⟨3607224,3883923⟩,
  ⟨3607165,3883868⟩,
  ⟨3607107,3883814⟩,
  ⟨3607048,3883759⟩,
  ⟨3606989,3883705⟩,
  ⟨3606931,3883651⟩,
  ⟨3606872,3883596⟩,
  ⟨3606814,3883542⟩,
  ⟨3606755,3883488⟩,
  ⟨3606696,3883434⟩,
  ⟨3606638,3883379⟩,
  ⟨3606579,3883325⟩,
  ⟨3606521,3883271⟩,
  ⟨3606462,3883216⟩,
  ⟨3606404,3883162⟩,
  ⟨3606345,3883108⟩,
  ⟨3606287,3883054⟩,
  ⟨3606228,3882999⟩
]

theorem screenA268900Block08928_08960 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08928 screenA268900Boundary08960 screenA268900Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8928 screenA268900Rows08928_08960 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08704_08768 : List CellEndpoint := screenA268900Rows08704_08736++screenA268900Rows08736_08768
theorem screenA268900Block08704_08768 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08704 screenA268900Boundary08768 screenA268900Rows08704_08768 :=
  screenA268900Block08704_08736.append screenA268900Block08736_08768

def screenA268900Rows08768_08832 : List CellEndpoint := screenA268900Rows08768_08800++screenA268900Rows08800_08832
theorem screenA268900Block08768_08832 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08768 screenA268900Boundary08832 screenA268900Rows08768_08832 :=
  screenA268900Block08768_08800.append screenA268900Block08800_08832

def screenA268900Rows08704_08832 : List CellEndpoint := screenA268900Rows08704_08768++screenA268900Rows08768_08832
theorem screenA268900Block08704_08832 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08704 screenA268900Boundary08832 screenA268900Rows08704_08832 :=
  screenA268900Block08704_08768.append screenA268900Block08768_08832

def screenA268900Rows08832_08896 : List CellEndpoint := screenA268900Rows08832_08864++screenA268900Rows08864_08896
theorem screenA268900Block08832_08896 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08832 screenA268900Boundary08896 screenA268900Rows08832_08896 :=
  screenA268900Block08832_08864.append screenA268900Block08864_08896

def screenA268900Rows08896_08960 : List CellEndpoint := screenA268900Rows08896_08928++screenA268900Rows08928_08960
theorem screenA268900Block08896_08960 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08896 screenA268900Boundary08960 screenA268900Rows08896_08960 :=
  screenA268900Block08896_08928.append screenA268900Block08928_08960

def screenA268900Rows08832_08960 : List CellEndpoint := screenA268900Rows08832_08896++screenA268900Rows08896_08960
theorem screenA268900Block08832_08960 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08832 screenA268900Boundary08960 screenA268900Rows08832_08960 :=
  screenA268900Block08832_08896.append screenA268900Block08896_08960

def screenA268900Rows08704_08960 : List CellEndpoint := screenA268900Rows08704_08832++screenA268900Rows08832_08960
theorem screenA268900Block08704_08960 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08704 screenA268900Boundary08960 screenA268900Rows08704_08960 :=
  screenA268900Block08704_08832.append screenA268900Block08832_08960

end V8.RealModel.ScreenGrid
