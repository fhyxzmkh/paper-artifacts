import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows08704_08736 : List CellEndpoint := [
  ⟨3695255,3966161⟩,
  ⟨3695197,3966106⟩,
  ⟨3695138,3966051⟩,
  ⟨3695079,3965997⟩,
  ⟨3695020,3965942⟩,
  ⟨3694962,3965887⟩,
  ⟨3694903,3965832⟩,
  ⟨3694844,3965778⟩,
  ⟨3694785,3965723⟩,
  ⟨3694727,3965668⟩,
  ⟨3694668,3965613⟩,
  ⟨3694609,3965559⟩,
  ⟨3694550,3965504⟩,
  ⟨3694492,3965449⟩,
  ⟨3694433,3965394⟩,
  ⟨3694374,3965340⟩,
  ⟨3694316,3965285⟩,
  ⟨3694257,3965230⟩,
  ⟨3694198,3965176⟩,
  ⟨3694140,3965121⟩,
  ⟨3694081,3965066⟩,
  ⟨3694022,3965011⟩,
  ⟨3693964,3964957⟩,
  ⟨3693905,3964902⟩,
  ⟨3693846,3964847⟩,
  ⟨3693788,3964793⟩,
  ⟨3693729,3964738⟩,
  ⟨3693670,3964684⟩,
  ⟨3693612,3964629⟩,
  ⟨3693553,3964574⟩,
  ⟨3693495,3964520⟩,
  ⟨3693436,3964465⟩
]

theorem screenA353500Block08704_08736 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08704 screenA353500Boundary08736 screenA353500Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8704 screenA353500Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08736_08768 : List CellEndpoint := [
  ⟨3693377,3964410⟩,
  ⟨3693319,3964356⟩,
  ⟨3693260,3964301⟩,
  ⟨3693202,3964247⟩,
  ⟨3693143,3964192⟩,
  ⟨3693084,3964137⟩,
  ⟨3693026,3964083⟩,
  ⟨3692967,3964028⟩,
  ⟨3692909,3963974⟩,
  ⟨3692850,3963919⟩,
  ⟨3692792,3963864⟩,
  ⟨3692733,3963810⟩,
  ⟨3692675,3963755⟩,
  ⟨3692616,3963701⟩,
  ⟨3692558,3963646⟩,
  ⟨3692499,3963592⟩,
  ⟨3692441,3963537⟩,
  ⟨3692382,3963483⟩,
  ⟨3692324,3963428⟩,
  ⟨3692265,3963374⟩,
  ⟨3692207,3963319⟩,
  ⟨3692148,3963265⟩,
  ⟨3692090,3963210⟩,
  ⟨3692031,3963156⟩,
  ⟨3691973,3963101⟩,
  ⟨3691914,3963047⟩,
  ⟨3691856,3962992⟩,
  ⟨3691797,3962938⟩,
  ⟨3691739,3962883⟩,
  ⟨3691681,3962829⟩,
  ⟨3691622,3962774⟩,
  ⟨3691564,3962720⟩
]

theorem screenA353500Block08736_08768 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08736 screenA353500Boundary08768 screenA353500Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8736 screenA353500Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08768_08800 : List CellEndpoint := [
  ⟨3691505,3962665⟩,
  ⟨3691447,3962611⟩,
  ⟨3691388,3962557⟩,
  ⟨3691330,3962502⟩,
  ⟨3691272,3962448⟩,
  ⟨3691213,3962393⟩,
  ⟨3691155,3962339⟩,
  ⟨3691097,3962285⟩,
  ⟨3691038,3962230⟩,
  ⟨3690980,3962176⟩,
  ⟨3690921,3962121⟩,
  ⟨3690863,3962067⟩,
  ⟨3690805,3962013⟩,
  ⟨3690746,3961958⟩,
  ⟨3690688,3961904⟩,
  ⟨3690630,3961850⟩,
  ⟨3690571,3961795⟩,
  ⟨3690513,3961741⟩,
  ⟨3690455,3961686⟩,
  ⟨3690397,3961632⟩,
  ⟨3690338,3961578⟩,
  ⟨3690280,3961523⟩,
  ⟨3690222,3961469⟩,
  ⟨3690163,3961415⟩,
  ⟨3690105,3961361⟩,
  ⟨3690047,3961306⟩,
  ⟨3689989,3961252⟩,
  ⟨3689930,3961198⟩,
  ⟨3689872,3961143⟩,
  ⟨3689814,3961089⟩,
  ⟨3689756,3961035⟩,
  ⟨3689697,3960981⟩
]

theorem screenA353500Block08768_08800 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08768 screenA353500Boundary08800 screenA353500Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8768 screenA353500Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08800_08832 : List CellEndpoint := [
  ⟨3689639,3960926⟩,
  ⟨3689581,3960872⟩,
  ⟨3689523,3960818⟩,
  ⟨3689464,3960763⟩,
  ⟨3689406,3960709⟩,
  ⟨3689348,3960655⟩,
  ⟨3689290,3960601⟩,
  ⟨3689232,3960547⟩,
  ⟨3689173,3960492⟩,
  ⟨3689115,3960438⟩,
  ⟨3689057,3960384⟩,
  ⟨3688999,3960330⟩,
  ⟨3688941,3960275⟩,
  ⟨3688883,3960221⟩,
  ⟨3688824,3960167⟩,
  ⟨3688766,3960113⟩,
  ⟨3688708,3960059⟩,
  ⟨3688650,3960005⟩,
  ⟨3688592,3959950⟩,
  ⟨3688534,3959896⟩,
  ⟨3688476,3959842⟩,
  ⟨3688418,3959788⟩,
  ⟨3688359,3959734⟩,
  ⟨3688301,3959680⟩,
  ⟨3688243,3959626⟩,
  ⟨3688185,3959571⟩,
  ⟨3688127,3959517⟩,
  ⟨3688069,3959463⟩,
  ⟨3688011,3959409⟩,
  ⟨3687953,3959355⟩,
  ⟨3687895,3959301⟩,
  ⟨3687837,3959247⟩
]

theorem screenA353500Block08800_08832 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08800 screenA353500Boundary08832 screenA353500Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8800 screenA353500Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08832_08864 : List CellEndpoint := [
  ⟨3687779,3959193⟩,
  ⟨3687721,3959139⟩,
  ⟨3687662,3959084⟩,
  ⟨3687604,3959030⟩,
  ⟨3687546,3958976⟩,
  ⟨3687488,3958922⟩,
  ⟨3687430,3958868⟩,
  ⟨3687372,3958814⟩,
  ⟨3687314,3958760⟩,
  ⟨3687256,3958706⟩,
  ⟨3687198,3958652⟩,
  ⟨3687140,3958598⟩,
  ⟨3687082,3958544⟩,
  ⟨3687024,3958490⟩,
  ⟨3686966,3958436⟩,
  ⟨3686908,3958382⟩,
  ⟨3686850,3958328⟩,
  ⟨3686792,3958274⟩,
  ⟨3686734,3958220⟩,
  ⟨3686676,3958166⟩,
  ⟨3686618,3958112⟩,
  ⟨3686560,3958058⟩,
  ⟨3686503,3958004⟩,
  ⟨3686445,3957950⟩,
  ⟨3686387,3957896⟩,
  ⟨3686329,3957842⟩,
  ⟨3686271,3957788⟩,
  ⟨3686213,3957734⟩,
  ⟨3686155,3957680⟩,
  ⟨3686097,3957626⟩,
  ⟨3686039,3957572⟩,
  ⟨3685981,3957519⟩
]

theorem screenA353500Block08832_08864 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08832 screenA353500Boundary08864 screenA353500Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8832 screenA353500Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08864_08896 : List CellEndpoint := [
  ⟨3685923,3957465⟩,
  ⟨3685866,3957411⟩,
  ⟨3685808,3957357⟩,
  ⟨3685750,3957303⟩,
  ⟨3685692,3957249⟩,
  ⟨3685634,3957195⟩,
  ⟨3685576,3957141⟩,
  ⟨3685518,3957087⟩,
  ⟨3685460,3957033⟩,
  ⟨3685403,3956980⟩,
  ⟨3685345,3956926⟩,
  ⟨3685287,3956872⟩,
  ⟨3685229,3956818⟩,
  ⟨3685171,3956764⟩,
  ⟨3685114,3956710⟩,
  ⟨3685056,3956657⟩,
  ⟨3684998,3956603⟩,
  ⟨3684940,3956549⟩,
  ⟨3684882,3956495⟩,
  ⟨3684825,3956441⟩,
  ⟨3684767,3956387⟩,
  ⟨3684709,3956334⟩,
  ⟨3684651,3956280⟩,
  ⟨3684594,3956226⟩,
  ⟨3684536,3956172⟩,
  ⟨3684478,3956118⟩,
  ⟨3684420,3956065⟩,
  ⟨3684363,3956011⟩,
  ⟨3684305,3955957⟩,
  ⟨3684247,3955903⟩,
  ⟨3684189,3955850⟩,
  ⟨3684132,3955796⟩
]

theorem screenA353500Block08864_08896 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08864 screenA353500Boundary08896 screenA353500Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8864 screenA353500Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08896_08928 : List CellEndpoint := [
  ⟨3684074,3955742⟩,
  ⟨3684016,3955688⟩,
  ⟨3683959,3955635⟩,
  ⟨3683901,3955581⟩,
  ⟨3683843,3955527⟩,
  ⟨3683786,3955474⟩,
  ⟨3683728,3955420⟩,
  ⟨3683670,3955366⟩,
  ⟨3683613,3955312⟩,
  ⟨3683555,3955259⟩,
  ⟨3683497,3955205⟩,
  ⟨3683440,3955151⟩,
  ⟨3683382,3955098⟩,
  ⟨3683324,3955044⟩,
  ⟨3683267,3954990⟩,
  ⟨3683209,3954937⟩,
  ⟨3683152,3954883⟩,
  ⟨3683094,3954829⟩,
  ⟨3683036,3954776⟩,
  ⟨3682979,3954722⟩,
  ⟨3682921,3954668⟩,
  ⟨3682864,3954615⟩,
  ⟨3682806,3954561⟩,
  ⟨3682748,3954508⟩,
  ⟨3682691,3954454⟩,
  ⟨3682633,3954400⟩,
  ⟨3682576,3954347⟩,
  ⟨3682518,3954293⟩,
  ⟨3682461,3954240⟩,
  ⟨3682403,3954186⟩,
  ⟨3682345,3954132⟩,
  ⟨3682288,3954079⟩
]

theorem screenA353500Block08896_08928 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08896 screenA353500Boundary08928 screenA353500Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8896 screenA353500Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08928_08960 : List CellEndpoint := [
  ⟨3682230,3954025⟩,
  ⟨3682173,3953972⟩,
  ⟨3682115,3953918⟩,
  ⟨3682058,3953865⟩,
  ⟨3682000,3953811⟩,
  ⟨3681943,3953757⟩,
  ⟨3681885,3953704⟩,
  ⟨3681828,3953650⟩,
  ⟨3681770,3953597⟩,
  ⟨3681713,3953543⟩,
  ⟨3681655,3953490⟩,
  ⟨3681598,3953436⟩,
  ⟨3681540,3953383⟩,
  ⟨3681483,3953329⟩,
  ⟨3681426,3953276⟩,
  ⟨3681368,3953222⟩,
  ⟨3681311,3953169⟩,
  ⟨3681253,3953115⟩,
  ⟨3681196,3953062⟩,
  ⟨3681138,3953008⟩,
  ⟨3681081,3952955⟩,
  ⟨3681024,3952901⟩,
  ⟨3680966,3952848⟩,
  ⟨3680909,3952795⟩,
  ⟨3680851,3952741⟩,
  ⟨3680794,3952688⟩,
  ⟨3680737,3952634⟩,
  ⟨3680679,3952581⟩,
  ⟨3680622,3952527⟩,
  ⟨3680564,3952474⟩,
  ⟨3680507,3952421⟩,
  ⟨3680450,3952367⟩
]

theorem screenA353500Block08928_08960 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08928 screenA353500Boundary08960 screenA353500Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8928 screenA353500Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08960_08992 : List CellEndpoint := [
  ⟨3680392,3952314⟩,
  ⟨3680335,3952260⟩,
  ⟨3680277,3952207⟩,
  ⟨3680220,3952154⟩,
  ⟨3680163,3952100⟩,
  ⟨3680105,3952047⟩,
  ⟨3680048,3951993⟩,
  ⟨3679991,3951940⟩,
  ⟨3679933,3951887⟩,
  ⟨3679876,3951833⟩,
  ⟨3679819,3951780⟩,
  ⟨3679761,3951727⟩,
  ⟨3679704,3951673⟩,
  ⟨3679647,3951620⟩,
  ⟨3679590,3951567⟩,
  ⟨3679532,3951513⟩,
  ⟨3679475,3951460⟩,
  ⟨3679418,3951407⟩,
  ⟨3679360,3951353⟩,
  ⟨3679303,3951300⟩,
  ⟨3679246,3951247⟩,
  ⟨3679189,3951194⟩,
  ⟨3679131,3951140⟩,
  ⟨3679074,3951087⟩,
  ⟨3679017,3951034⟩,
  ⟨3678960,3950980⟩,
  ⟨3678903,3950927⟩,
  ⟨3678845,3950874⟩,
  ⟨3678788,3950821⟩,
  ⟨3678731,3950767⟩,
  ⟨3678674,3950714⟩,
  ⟨3678616,3950661⟩
]

theorem screenA353500Block08960_08992 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08960 screenA353500Boundary08992 screenA353500Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8960 screenA353500Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08992_09024 : List CellEndpoint := [
  ⟨3678559,3950608⟩,
  ⟨3678502,3950554⟩,
  ⟨3678445,3950501⟩,
  ⟨3678388,3950448⟩,
  ⟨3678331,3950395⟩,
  ⟨3678273,3950342⟩,
  ⟨3678216,3950288⟩,
  ⟨3678159,3950235⟩,
  ⟨3678102,3950182⟩,
  ⟨3678045,3950129⟩,
  ⟨3677988,3950076⟩,
  ⟨3677930,3950023⟩,
  ⟨3677873,3949969⟩,
  ⟨3677816,3949916⟩,
  ⟨3677759,3949863⟩,
  ⟨3677702,3949810⟩,
  ⟨3677645,3949757⟩,
  ⟨3677588,3949704⟩,
  ⟨3677531,3949650⟩,
  ⟨3677474,3949597⟩,
  ⟨3677417,3949544⟩,
  ⟨3677359,3949491⟩,
  ⟨3677302,3949438⟩,
  ⟨3677245,3949385⟩,
  ⟨3677188,3949332⟩,
  ⟨3677131,3949279⟩,
  ⟨3677074,3949226⟩,
  ⟨3677017,3949172⟩,
  ⟨3676960,3949119⟩,
  ⟨3676903,3949066⟩,
  ⟨3676846,3949013⟩,
  ⟨3676789,3948960⟩
]

theorem screenA353500Block08992_09024 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08992 screenA353500Boundary09024 screenA353500Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8992 screenA353500Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09024_09056 : List CellEndpoint := [
  ⟨3676732,3948907⟩,
  ⟨3676675,3948854⟩,
  ⟨3676618,3948801⟩,
  ⟨3676561,3948748⟩,
  ⟨3676504,3948695⟩,
  ⟨3676447,3948642⟩,
  ⟨3676390,3948589⟩,
  ⟨3676333,3948536⟩,
  ⟨3676276,3948483⟩,
  ⟨3676219,3948430⟩,
  ⟨3676162,3948377⟩,
  ⟨3676105,3948324⟩,
  ⟨3676048,3948271⟩,
  ⟨3675991,3948218⟩,
  ⟨3675934,3948165⟩,
  ⟨3675877,3948112⟩,
  ⟨3675820,3948059⟩,
  ⟨3675763,3948006⟩,
  ⟨3675707,3947953⟩,
  ⟨3675650,3947900⟩,
  ⟨3675593,3947847⟩,
  ⟨3675536,3947794⟩,
  ⟨3675479,3947741⟩,
  ⟨3675422,3947688⟩,
  ⟨3675365,3947635⟩,
  ⟨3675308,3947582⟩,
  ⟨3675251,3947529⟩,
  ⟨3675194,3947476⟩,
  ⟨3675138,3947423⟩,
  ⟨3675081,3947370⟩,
  ⟨3675024,3947318⟩,
  ⟨3674967,3947265⟩
]

theorem screenA353500Block09024_09056 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09024 screenA353500Boundary09056 screenA353500Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9024 screenA353500Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09056_09088 : List CellEndpoint := [
  ⟨3674910,3947212⟩,
  ⟨3674853,3947159⟩,
  ⟨3674796,3947106⟩,
  ⟨3674740,3947053⟩,
  ⟨3674683,3947000⟩,
  ⟨3674626,3946947⟩,
  ⟨3674569,3946895⟩,
  ⟨3674512,3946842⟩,
  ⟨3674456,3946789⟩,
  ⟨3674399,3946736⟩,
  ⟨3674342,3946683⟩,
  ⟨3674285,3946630⟩,
  ⟨3674228,3946577⟩,
  ⟨3674172,3946525⟩,
  ⟨3674115,3946472⟩,
  ⟨3674058,3946419⟩,
  ⟨3674001,3946366⟩,
  ⟨3673944,3946313⟩,
  ⟨3673888,3946261⟩,
  ⟨3673831,3946208⟩,
  ⟨3673774,3946155⟩,
  ⟨3673717,3946102⟩,
  ⟨3673661,3946049⟩,
  ⟨3673604,3945997⟩,
  ⟨3673547,3945944⟩,
  ⟨3673491,3945891⟩,
  ⟨3673434,3945838⟩,
  ⟨3673377,3945786⟩,
  ⟨3673320,3945733⟩,
  ⟨3673264,3945680⟩,
  ⟨3673207,3945627⟩,
  ⟨3673150,3945575⟩
]

theorem screenA353500Block09056_09088 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09056 screenA353500Boundary09088 screenA353500Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9056 screenA353500Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09088_09120 : List CellEndpoint := [
  ⟨3673094,3945522⟩,
  ⟨3673037,3945469⟩,
  ⟨3672980,3945416⟩,
  ⟨3672924,3945364⟩,
  ⟨3672867,3945311⟩,
  ⟨3672810,3945258⟩,
  ⟨3672754,3945206⟩,
  ⟨3672697,3945153⟩,
  ⟨3672640,3945100⟩,
  ⟨3672584,3945048⟩,
  ⟨3672527,3944995⟩,
  ⟨3672470,3944942⟩,
  ⟨3672414,3944889⟩,
  ⟨3672357,3944837⟩,
  ⟨3672301,3944784⟩,
  ⟨3672244,3944732⟩,
  ⟨3672187,3944679⟩,
  ⟨3672131,3944626⟩,
  ⟨3672074,3944574⟩,
  ⟨3672018,3944521⟩,
  ⟨3671961,3944468⟩,
  ⟨3671904,3944416⟩,
  ⟨3671848,3944363⟩,
  ⟨3671791,3944310⟩,
  ⟨3671735,3944258⟩,
  ⟨3671678,3944205⟩,
  ⟨3671622,3944153⟩,
  ⟨3671565,3944100⟩,
  ⟨3671508,3944047⟩,
  ⟨3671452,3943995⟩,
  ⟨3671395,3943942⟩,
  ⟨3671339,3943890⟩
]

theorem screenA353500Block09088_09120 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09088 screenA353500Boundary09120 screenA353500Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9088 screenA353500Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09120_09152 : List CellEndpoint := [
  ⟨3671282,3943837⟩,
  ⟨3671226,3943785⟩,
  ⟨3671169,3943732⟩,
  ⟨3671113,3943680⟩,
  ⟨3671056,3943627⟩,
  ⟨3671000,3943574⟩,
  ⟨3670943,3943522⟩,
  ⟨3670887,3943469⟩,
  ⟨3670830,3943417⟩,
  ⟨3670774,3943364⟩,
  ⟨3670717,3943312⟩,
  ⟨3670661,3943259⟩,
  ⟨3670605,3943207⟩,
  ⟨3670548,3943154⟩,
  ⟨3670492,3943102⟩,
  ⟨3670435,3943049⟩,
  ⟨3670379,3942997⟩,
  ⟨3670322,3942944⟩,
  ⟨3670266,3942892⟩,
  ⟨3670209,3942839⟩,
  ⟨3670153,3942787⟩,
  ⟨3670097,3942734⟩,
  ⟨3670040,3942682⟩,
  ⟨3669984,3942630⟩,
  ⟨3669927,3942577⟩,
  ⟨3669871,3942525⟩,
  ⟨3669815,3942472⟩,
  ⟨3669758,3942420⟩,
  ⟨3669702,3942367⟩,
  ⟨3669646,3942315⟩,
  ⟨3669589,3942263⟩,
  ⟨3669533,3942210⟩
]

theorem screenA353500Block09120_09152 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09120 screenA353500Boundary09152 screenA353500Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9120 screenA353500Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09152_09184 : List CellEndpoint := [
  ⟨3669477,3942158⟩,
  ⟨3669420,3942105⟩,
  ⟨3669364,3942053⟩,
  ⟨3669307,3942001⟩,
  ⟨3669251,3941948⟩,
  ⟨3669195,3941896⟩,
  ⟨3669138,3941843⟩,
  ⟨3669082,3941791⟩,
  ⟨3669026,3941739⟩,
  ⟨3668970,3941686⟩,
  ⟨3668913,3941634⟩,
  ⟨3668857,3941582⟩,
  ⟨3668801,3941529⟩,
  ⟨3668744,3941477⟩,
  ⟨3668688,3941425⟩,
  ⟨3668632,3941372⟩,
  ⟨3668576,3941320⟩,
  ⟨3668519,3941268⟩,
  ⟨3668463,3941215⟩,
  ⟨3668407,3941163⟩,
  ⟨3668350,3941111⟩,
  ⟨3668294,3941059⟩,
  ⟨3668238,3941006⟩,
  ⟨3668182,3940954⟩,
  ⟨3668126,3940902⟩,
  ⟨3668069,3940849⟩,
  ⟨3668013,3940797⟩,
  ⟨3667957,3940745⟩,
  ⟨3667901,3940693⟩,
  ⟨3667844,3940640⟩,
  ⟨3667788,3940588⟩,
  ⟨3667732,3940536⟩
]

theorem screenA353500Block09152_09184 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09152 screenA353500Boundary09184 screenA353500Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9152 screenA353500Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows09184_09216 : List CellEndpoint := [
  ⟨3667676,3940484⟩,
  ⟨3667620,3940431⟩,
  ⟨3667563,3940379⟩,
  ⟨3667507,3940327⟩,
  ⟨3667451,3940275⟩,
  ⟨3667395,3940222⟩,
  ⟨3667339,3940170⟩,
  ⟨3667283,3940118⟩,
  ⟨3667227,3940066⟩,
  ⟨3667170,3940014⟩,
  ⟨3667114,3939962⟩,
  ⟨3667058,3939909⟩,
  ⟨3667002,3939857⟩,
  ⟨3666946,3939805⟩,
  ⟨3666890,3939753⟩,
  ⟨3666834,3939701⟩,
  ⟨3666777,3939648⟩,
  ⟨3666721,3939596⟩,
  ⟨3666665,3939544⟩,
  ⟨3666609,3939492⟩,
  ⟨3666553,3939440⟩,
  ⟨3666497,3939388⟩,
  ⟨3666441,3939336⟩,
  ⟨3666385,3939284⟩,
  ⟨3666329,3939231⟩,
  ⟨3666273,3939179⟩,
  ⟨3666217,3939127⟩,
  ⟨3666161,3939075⟩,
  ⟨3666105,3939023⟩,
  ⟨3666049,3938971⟩,
  ⟨3665993,3938919⟩,
  ⟨3665936,3938867⟩
]

theorem screenA353500Block09184_09216 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09184 screenA353500Boundary09216 screenA353500Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 9184 screenA353500Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08704_08768 : List CellEndpoint := screenA353500Rows08704_08736++screenA353500Rows08736_08768
theorem screenA353500Block08704_08768 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08704 screenA353500Boundary08768 screenA353500Rows08704_08768 :=
  screenA353500Block08704_08736.append screenA353500Block08736_08768

def screenA353500Rows08768_08832 : List CellEndpoint := screenA353500Rows08768_08800++screenA353500Rows08800_08832
theorem screenA353500Block08768_08832 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08768 screenA353500Boundary08832 screenA353500Rows08768_08832 :=
  screenA353500Block08768_08800.append screenA353500Block08800_08832

def screenA353500Rows08704_08832 : List CellEndpoint := screenA353500Rows08704_08768++screenA353500Rows08768_08832
theorem screenA353500Block08704_08832 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08704 screenA353500Boundary08832 screenA353500Rows08704_08832 :=
  screenA353500Block08704_08768.append screenA353500Block08768_08832

def screenA353500Rows08832_08896 : List CellEndpoint := screenA353500Rows08832_08864++screenA353500Rows08864_08896
theorem screenA353500Block08832_08896 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08832 screenA353500Boundary08896 screenA353500Rows08832_08896 :=
  screenA353500Block08832_08864.append screenA353500Block08864_08896

def screenA353500Rows08896_08960 : List CellEndpoint := screenA353500Rows08896_08928++screenA353500Rows08928_08960
theorem screenA353500Block08896_08960 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08896 screenA353500Boundary08960 screenA353500Rows08896_08960 :=
  screenA353500Block08896_08928.append screenA353500Block08928_08960

def screenA353500Rows08832_08960 : List CellEndpoint := screenA353500Rows08832_08896++screenA353500Rows08896_08960
theorem screenA353500Block08832_08960 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08832 screenA353500Boundary08960 screenA353500Rows08832_08960 :=
  screenA353500Block08832_08896.append screenA353500Block08896_08960

def screenA353500Rows08704_08960 : List CellEndpoint := screenA353500Rows08704_08832++screenA353500Rows08832_08960
theorem screenA353500Block08704_08960 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08704 screenA353500Boundary08960 screenA353500Rows08704_08960 :=
  screenA353500Block08704_08832.append screenA353500Block08832_08960

def screenA353500Rows08960_09024 : List CellEndpoint := screenA353500Rows08960_08992++screenA353500Rows08992_09024
theorem screenA353500Block08960_09024 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08960 screenA353500Boundary09024 screenA353500Rows08960_09024 :=
  screenA353500Block08960_08992.append screenA353500Block08992_09024

def screenA353500Rows09024_09088 : List CellEndpoint := screenA353500Rows09024_09056++screenA353500Rows09056_09088
theorem screenA353500Block09024_09088 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09024 screenA353500Boundary09088 screenA353500Rows09024_09088 :=
  screenA353500Block09024_09056.append screenA353500Block09056_09088

def screenA353500Rows08960_09088 : List CellEndpoint := screenA353500Rows08960_09024++screenA353500Rows09024_09088
theorem screenA353500Block08960_09088 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08960 screenA353500Boundary09088 screenA353500Rows08960_09088 :=
  screenA353500Block08960_09024.append screenA353500Block09024_09088

def screenA353500Rows09088_09152 : List CellEndpoint := screenA353500Rows09088_09120++screenA353500Rows09120_09152
theorem screenA353500Block09088_09152 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09088 screenA353500Boundary09152 screenA353500Rows09088_09152 :=
  screenA353500Block09088_09120.append screenA353500Block09120_09152

def screenA353500Rows09152_09216 : List CellEndpoint := screenA353500Rows09152_09184++screenA353500Rows09184_09216
theorem screenA353500Block09152_09216 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09152 screenA353500Boundary09216 screenA353500Rows09152_09216 :=
  screenA353500Block09152_09184.append screenA353500Block09184_09216

def screenA353500Rows09088_09216 : List CellEndpoint := screenA353500Rows09088_09152++screenA353500Rows09152_09216
theorem screenA353500Block09088_09216 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09088 screenA353500Boundary09216 screenA353500Rows09088_09216 :=
  screenA353500Block09088_09152.append screenA353500Block09152_09216

def screenA353500Rows08960_09216 : List CellEndpoint := screenA353500Rows08960_09088++screenA353500Rows09088_09216
theorem screenA353500Block08960_09216 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08960 screenA353500Boundary09216 screenA353500Rows08960_09216 :=
  screenA353500Block08960_09088.append screenA353500Block09088_09216

def screenA353500Rows08704_09216 : List CellEndpoint := screenA353500Rows08704_08960++screenA353500Rows08960_09216
theorem screenA353500Block08704_09216 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08704 screenA353500Boundary09216 screenA353500Rows08704_09216 :=
  screenA353500Block08704_08960.append screenA353500Block08960_09216

end V8.RealModel.ScreenGrid
