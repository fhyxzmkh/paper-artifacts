import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows08704_08736 : List CellEndpoint := [
  ⟨3599226,3876513⟩,
  ⟨3599166,3876457⟩,
  ⟨3599106,3876401⟩,
  ⟨3599045,3876345⟩,
  ⟨3598985,3876289⟩,
  ⟨3598925,3876233⟩,
  ⟨3598864,3876178⟩,
  ⟨3598804,3876122⟩,
  ⟨3598744,3876066⟩,
  ⟨3598683,3876010⟩,
  ⟨3598623,3875954⟩,
  ⟨3598563,3875898⟩,
  ⟨3598502,3875842⟩,
  ⟨3598442,3875786⟩,
  ⟨3598382,3875731⟩,
  ⟨3598321,3875675⟩,
  ⟨3598261,3875619⟩,
  ⟨3598201,3875563⟩,
  ⟨3598140,3875507⟩,
  ⟨3598080,3875451⟩,
  ⟨3598020,3875396⟩,
  ⟨3597960,3875340⟩,
  ⟨3597899,3875284⟩,
  ⟨3597839,3875228⟩,
  ⟨3597779,3875172⟩,
  ⟨3597719,3875117⟩,
  ⟨3597658,3875061⟩,
  ⟨3597598,3875005⟩,
  ⟨3597538,3874949⟩,
  ⟨3597478,3874893⟩,
  ⟨3597417,3874838⟩,
  ⟨3597357,3874782⟩
]

theorem screenA247400Block08704_08736 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08704 screenA247400Boundary08736 screenA247400Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8704 screenA247400Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08736_08768 : List CellEndpoint := [
  ⟨3597297,3874726⟩,
  ⟨3597237,3874670⟩,
  ⟨3597177,3874615⟩,
  ⟨3597116,3874559⟩,
  ⟨3597056,3874503⟩,
  ⟨3596996,3874447⟩,
  ⟨3596936,3874392⟩,
  ⟨3596876,3874336⟩,
  ⟨3596816,3874280⟩,
  ⟨3596755,3874225⟩,
  ⟨3596695,3874169⟩,
  ⟨3596635,3874113⟩,
  ⟨3596575,3874057⟩,
  ⟨3596515,3874002⟩,
  ⟨3596455,3873946⟩,
  ⟨3596395,3873890⟩,
  ⟨3596335,3873835⟩,
  ⟨3596274,3873779⟩,
  ⟨3596214,3873723⟩,
  ⟨3596154,3873668⟩,
  ⟨3596094,3873612⟩,
  ⟨3596034,3873557⟩,
  ⟨3595974,3873501⟩,
  ⟨3595914,3873445⟩,
  ⟨3595854,3873390⟩,
  ⟨3595794,3873334⟩,
  ⟨3595734,3873278⟩,
  ⟨3595674,3873223⟩,
  ⟨3595614,3873167⟩,
  ⟨3595554,3873112⟩,
  ⟨3595494,3873056⟩,
  ⟨3595434,3873000⟩
]

theorem screenA247400Block08736_08768 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08736 screenA247400Boundary08768 screenA247400Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8736 screenA247400Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08768_08800 : List CellEndpoint := [
  ⟨3595374,3872945⟩,
  ⟨3595314,3872889⟩,
  ⟨3595254,3872834⟩,
  ⟨3595194,3872778⟩,
  ⟨3595134,3872723⟩,
  ⟨3595074,3872667⟩,
  ⟨3595014,3872612⟩,
  ⟨3594954,3872556⟩,
  ⟨3594894,3872501⟩,
  ⟨3594834,3872445⟩,
  ⟨3594774,3872389⟩,
  ⟨3594714,3872334⟩,
  ⟨3594654,3872278⟩,
  ⟨3594594,3872223⟩,
  ⟨3594534,3872167⟩,
  ⟨3594474,3872112⟩,
  ⟨3594414,3872056⟩,
  ⟨3594354,3872001⟩,
  ⟨3594294,3871946⟩,
  ⟨3594234,3871890⟩,
  ⟨3594174,3871835⟩,
  ⟨3594114,3871779⟩,
  ⟨3594054,3871724⟩,
  ⟨3593995,3871668⟩,
  ⟨3593935,3871613⟩,
  ⟨3593875,3871557⟩,
  ⟨3593815,3871502⟩,
  ⟨3593755,3871447⟩,
  ⟨3593695,3871391⟩,
  ⟨3593635,3871336⟩,
  ⟨3593575,3871280⟩,
  ⟨3593516,3871225⟩
]

theorem screenA247400Block08768_08800 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08768 screenA247400Boundary08800 screenA247400Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8768 screenA247400Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08800_08832 : List CellEndpoint := [
  ⟨3593456,3871169⟩,
  ⟨3593396,3871114⟩,
  ⟨3593336,3871059⟩,
  ⟨3593276,3871003⟩,
  ⟨3593216,3870948⟩,
  ⟨3593157,3870893⟩,
  ⟨3593097,3870837⟩,
  ⟨3593037,3870782⟩,
  ⟨3592977,3870727⟩,
  ⟨3592917,3870671⟩,
  ⟨3592858,3870616⟩,
  ⟨3592798,3870560⟩,
  ⟨3592738,3870505⟩,
  ⟨3592678,3870450⟩,
  ⟨3592619,3870395⟩,
  ⟨3592559,3870339⟩,
  ⟨3592499,3870284⟩,
  ⟨3592439,3870229⟩,
  ⟨3592380,3870173⟩,
  ⟨3592320,3870118⟩,
  ⟨3592260,3870063⟩,
  ⟨3592200,3870007⟩,
  ⟨3592141,3869952⟩,
  ⟨3592081,3869897⟩,
  ⟨3592021,3869842⟩,
  ⟨3591962,3869786⟩,
  ⟨3591902,3869731⟩,
  ⟨3591842,3869676⟩,
  ⟨3591783,3869621⟩,
  ⟨3591723,3869565⟩,
  ⟨3591663,3869510⟩,
  ⟨3591603,3869455⟩
]

theorem screenA247400Block08800_08832 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08800 screenA247400Boundary08832 screenA247400Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8800 screenA247400Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08832_08864 : List CellEndpoint := [
  ⟨3591544,3869400⟩,
  ⟨3591484,3869345⟩,
  ⟨3591425,3869289⟩,
  ⟨3591365,3869234⟩,
  ⟨3591305,3869179⟩,
  ⟨3591246,3869124⟩,
  ⟨3591186,3869069⟩,
  ⟨3591126,3869013⟩,
  ⟨3591067,3868958⟩,
  ⟨3591007,3868903⟩,
  ⟨3590947,3868848⟩,
  ⟨3590888,3868793⟩,
  ⟨3590828,3868738⟩,
  ⟨3590769,3868682⟩,
  ⟨3590709,3868627⟩,
  ⟨3590650,3868572⟩,
  ⟨3590590,3868517⟩,
  ⟨3590530,3868462⟩,
  ⟨3590471,3868407⟩,
  ⟨3590411,3868352⟩,
  ⟨3590352,3868297⟩,
  ⟨3590292,3868241⟩,
  ⟨3590233,3868186⟩,
  ⟨3590173,3868131⟩,
  ⟨3590114,3868076⟩,
  ⟨3590054,3868021⟩,
  ⟨3589994,3867966⟩,
  ⟨3589935,3867911⟩,
  ⟨3589875,3867856⟩,
  ⟨3589816,3867801⟩,
  ⟨3589756,3867746⟩,
  ⟨3589697,3867691⟩
]

theorem screenA247400Block08832_08864 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08832 screenA247400Boundary08864 screenA247400Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8832 screenA247400Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08864_08896 : List CellEndpoint := [
  ⟨3589637,3867636⟩,
  ⟨3589578,3867581⟩,
  ⟨3589519,3867526⟩,
  ⟨3589459,3867471⟩,
  ⟨3589400,3867416⟩,
  ⟨3589340,3867361⟩,
  ⟨3589281,3867306⟩,
  ⟨3589221,3867251⟩,
  ⟨3589162,3867196⟩,
  ⟨3589102,3867141⟩,
  ⟨3589043,3867086⟩,
  ⟨3588983,3867031⟩,
  ⟨3588924,3866976⟩,
  ⟨3588865,3866921⟩,
  ⟨3588805,3866866⟩,
  ⟨3588746,3866811⟩,
  ⟨3588686,3866756⟩,
  ⟨3588627,3866701⟩,
  ⟨3588568,3866646⟩,
  ⟨3588508,3866591⟩,
  ⟨3588449,3866536⟩,
  ⟨3588389,3866481⟩,
  ⟨3588330,3866426⟩,
  ⟨3588271,3866371⟩,
  ⟨3588211,3866316⟩,
  ⟨3588152,3866262⟩,
  ⟨3588093,3866207⟩,
  ⟨3588033,3866152⟩,
  ⟨3587974,3866097⟩,
  ⟨3587915,3866042⟩,
  ⟨3587855,3865987⟩,
  ⟨3587796,3865932⟩
]

theorem screenA247400Block08864_08896 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08864 screenA247400Boundary08896 screenA247400Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8864 screenA247400Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08896_08928 : List CellEndpoint := [
  ⟨3587737,3865877⟩,
  ⟨3587677,3865822⟩,
  ⟨3587618,3865768⟩,
  ⟨3587559,3865713⟩,
  ⟨3587500,3865658⟩,
  ⟨3587440,3865603⟩,
  ⟨3587381,3865548⟩,
  ⟨3587322,3865493⟩,
  ⟨3587262,3865439⟩,
  ⟨3587203,3865384⟩,
  ⟨3587144,3865329⟩,
  ⟨3587085,3865274⟩,
  ⟨3587025,3865219⟩,
  ⟨3586966,3865165⟩,
  ⟨3586907,3865110⟩,
  ⟨3586848,3865055⟩,
  ⟨3586788,3865000⟩,
  ⟨3586729,3864945⟩,
  ⟨3586670,3864891⟩,
  ⟨3586611,3864836⟩,
  ⟨3586552,3864781⟩,
  ⟨3586492,3864726⟩,
  ⟨3586433,3864672⟩,
  ⟨3586374,3864617⟩,
  ⟨3586315,3864562⟩,
  ⟨3586256,3864507⟩,
  ⟨3586196,3864453⟩,
  ⟨3586137,3864398⟩,
  ⟨3586078,3864343⟩,
  ⟨3586019,3864289⟩,
  ⟨3585960,3864234⟩,
  ⟨3585901,3864179⟩
]

theorem screenA247400Block08896_08928 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08896 screenA247400Boundary08928 screenA247400Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8896 screenA247400Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08928_08960 : List CellEndpoint := [
  ⟨3585842,3864125⟩,
  ⟨3585782,3864070⟩,
  ⟨3585723,3864015⟩,
  ⟨3585664,3863960⟩,
  ⟨3585605,3863906⟩,
  ⟨3585546,3863851⟩,
  ⟨3585487,3863797⟩,
  ⟨3585428,3863742⟩,
  ⟨3585369,3863687⟩,
  ⟨3585310,3863633⟩,
  ⟨3585250,3863578⟩,
  ⟨3585191,3863523⟩,
  ⟨3585132,3863469⟩,
  ⟨3585073,3863414⟩,
  ⟨3585014,3863359⟩,
  ⟨3584955,3863305⟩,
  ⟨3584896,3863250⟩,
  ⟨3584837,3863196⟩,
  ⟨3584778,3863141⟩,
  ⟨3584719,3863086⟩,
  ⟨3584660,3863032⟩,
  ⟨3584601,3862977⟩,
  ⟨3584542,3862923⟩,
  ⟨3584483,3862868⟩,
  ⟨3584424,3862814⟩,
  ⟨3584365,3862759⟩,
  ⟨3584306,3862704⟩,
  ⟨3584247,3862650⟩,
  ⟨3584188,3862595⟩,
  ⟨3584129,3862541⟩,
  ⟨3584070,3862486⟩,
  ⟨3584011,3862432⟩
]

theorem screenA247400Block08928_08960 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08928 screenA247400Boundary08960 screenA247400Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8928 screenA247400Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08960_08992 : List CellEndpoint := [
  ⟨3583952,3862377⟩,
  ⟨3583893,3862323⟩,
  ⟨3583834,3862268⟩,
  ⟨3583775,3862214⟩,
  ⟨3583716,3862159⟩,
  ⟨3583657,3862105⟩,
  ⟨3583598,3862050⟩,
  ⟨3583539,3861996⟩,
  ⟨3583481,3861941⟩,
  ⟨3583422,3861887⟩,
  ⟨3583363,3861832⟩,
  ⟨3583304,3861778⟩,
  ⟨3583245,3861724⟩,
  ⟨3583186,3861669⟩,
  ⟨3583127,3861615⟩,
  ⟨3583068,3861560⟩,
  ⟨3583009,3861506⟩,
  ⟨3582951,3861451⟩,
  ⟨3582892,3861397⟩,
  ⟨3582833,3861342⟩,
  ⟨3582774,3861288⟩,
  ⟨3582715,3861234⟩,
  ⟨3582656,3861179⟩,
  ⟨3582597,3861125⟩,
  ⟨3582539,3861071⟩,
  ⟨3582480,3861016⟩,
  ⟨3582421,3860962⟩,
  ⟨3582362,3860907⟩,
  ⟨3582303,3860853⟩,
  ⟨3582244,3860799⟩,
  ⟨3582186,3860744⟩,
  ⟨3582127,3860690⟩
]

theorem screenA247400Block08960_08992 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08960 screenA247400Boundary08992 screenA247400Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8960 screenA247400Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08992_09024 : List CellEndpoint := [
  ⟨3582068,3860636⟩,
  ⟨3582009,3860581⟩,
  ⟨3581950,3860527⟩,
  ⟨3581892,3860473⟩,
  ⟨3581833,3860418⟩,
  ⟨3581774,3860364⟩,
  ⟨3581715,3860310⟩,
  ⟨3581657,3860255⟩,
  ⟨3581598,3860201⟩,
  ⟨3581539,3860147⟩,
  ⟨3581480,3860092⟩,
  ⟨3581422,3860038⟩,
  ⟨3581363,3859984⟩,
  ⟨3581304,3859930⟩,
  ⟨3581245,3859875⟩,
  ⟨3581187,3859821⟩,
  ⟨3581128,3859767⟩,
  ⟨3581069,3859713⟩,
  ⟨3581011,3859658⟩,
  ⟨3580952,3859604⟩,
  ⟨3580893,3859550⟩,
  ⟨3580835,3859496⟩,
  ⟨3580776,3859441⟩,
  ⟨3580717,3859387⟩,
  ⟨3580659,3859333⟩,
  ⟨3580600,3859279⟩,
  ⟨3580541,3859224⟩,
  ⟨3580483,3859170⟩,
  ⟨3580424,3859116⟩,
  ⟨3580365,3859062⟩,
  ⟨3580307,3859008⟩,
  ⟨3580248,3858954⟩
]

theorem screenA247400Block08992_09024 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08992 screenA247400Boundary09024 screenA247400Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 8992 screenA247400Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09024_09056 : List CellEndpoint := [
  ⟨3580189,3858899⟩,
  ⟨3580131,3858845⟩,
  ⟨3580072,3858791⟩,
  ⟨3580014,3858737⟩,
  ⟨3579955,3858683⟩,
  ⟨3579896,3858629⟩,
  ⟨3579838,3858574⟩,
  ⟨3579779,3858520⟩,
  ⟨3579721,3858466⟩,
  ⟨3579662,3858412⟩,
  ⟨3579603,3858358⟩,
  ⟨3579545,3858304⟩,
  ⟨3579486,3858250⟩,
  ⟨3579428,3858196⟩,
  ⟨3579369,3858141⟩,
  ⟨3579311,3858087⟩,
  ⟨3579252,3858033⟩,
  ⟨3579194,3857979⟩,
  ⟨3579135,3857925⟩,
  ⟨3579077,3857871⟩,
  ⟨3579018,3857817⟩,
  ⟨3578959,3857763⟩,
  ⟨3578901,3857709⟩,
  ⟨3578842,3857655⟩,
  ⟨3578784,3857601⟩,
  ⟨3578725,3857547⟩,
  ⟨3578667,3857493⟩,
  ⟨3578608,3857439⟩,
  ⟨3578550,3857385⟩,
  ⟨3578492,3857331⟩,
  ⟨3578433,3857277⟩,
  ⟨3578375,3857223⟩
]

theorem screenA247400Block09024_09056 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09024 screenA247400Boundary09056 screenA247400Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9024 screenA247400Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09056_09088 : List CellEndpoint := [
  ⟨3578316,3857169⟩,
  ⟨3578258,3857115⟩,
  ⟨3578199,3857061⟩,
  ⟨3578141,3857007⟩,
  ⟨3578082,3856953⟩,
  ⟨3578024,3856899⟩,
  ⟨3577966,3856845⟩,
  ⟨3577907,3856791⟩,
  ⟨3577849,3856737⟩,
  ⟨3577790,3856683⟩,
  ⟨3577732,3856629⟩,
  ⟨3577674,3856575⟩,
  ⟨3577615,3856521⟩,
  ⟨3577557,3856467⟩,
  ⟨3577498,3856413⟩,
  ⟨3577440,3856359⟩,
  ⟨3577382,3856305⟩,
  ⟨3577323,3856251⟩,
  ⟨3577265,3856197⟩,
  ⟨3577207,3856144⟩,
  ⟨3577148,3856090⟩,
  ⟨3577090,3856036⟩,
  ⟨3577032,3855982⟩,
  ⟨3576973,3855928⟩,
  ⟨3576915,3855874⟩,
  ⟨3576857,3855820⟩,
  ⟨3576798,3855766⟩,
  ⟨3576740,3855712⟩,
  ⟨3576682,3855659⟩,
  ⟨3576623,3855605⟩,
  ⟨3576565,3855551⟩,
  ⟨3576507,3855497⟩
]

theorem screenA247400Block09056_09088 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09056 screenA247400Boundary09088 screenA247400Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9056 screenA247400Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09088_09120 : List CellEndpoint := [
  ⟨3576448,3855443⟩,
  ⟨3576390,3855389⟩,
  ⟨3576332,3855336⟩,
  ⟨3576274,3855282⟩,
  ⟨3576215,3855228⟩,
  ⟨3576157,3855174⟩,
  ⟨3576099,3855120⟩,
  ⟨3576041,3855067⟩,
  ⟨3575982,3855013⟩,
  ⟨3575924,3854959⟩,
  ⟨3575866,3854905⟩,
  ⟨3575808,3854851⟩,
  ⟨3575749,3854798⟩,
  ⟨3575691,3854744⟩,
  ⟨3575633,3854690⟩,
  ⟨3575575,3854636⟩,
  ⟨3575517,3854583⟩,
  ⟨3575458,3854529⟩,
  ⟨3575400,3854475⟩,
  ⟨3575342,3854421⟩,
  ⟨3575284,3854368⟩,
  ⟨3575226,3854314⟩,
  ⟨3575168,3854260⟩,
  ⟨3575109,3854206⟩,
  ⟨3575051,3854153⟩,
  ⟨3574993,3854099⟩,
  ⟨3574935,3854045⟩,
  ⟨3574877,3853992⟩,
  ⟨3574819,3853938⟩,
  ⟨3574761,3853884⟩,
  ⟨3574702,3853831⟩,
  ⟨3574644,3853777⟩
]

theorem screenA247400Block09088_09120 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09088 screenA247400Boundary09120 screenA247400Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9088 screenA247400Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09120_09152 : List CellEndpoint := [
  ⟨3574586,3853723⟩,
  ⟨3574528,3853670⟩,
  ⟨3574470,3853616⟩,
  ⟨3574412,3853562⟩,
  ⟨3574354,3853509⟩,
  ⟨3574296,3853455⟩,
  ⟨3574238,3853401⟩,
  ⟨3574179,3853348⟩,
  ⟨3574121,3853294⟩,
  ⟨3574063,3853240⟩,
  ⟨3574005,3853187⟩,
  ⟨3573947,3853133⟩,
  ⟨3573889,3853080⟩,
  ⟨3573831,3853026⟩,
  ⟨3573773,3852972⟩,
  ⟨3573715,3852919⟩,
  ⟨3573657,3852865⟩,
  ⟨3573599,3852812⟩,
  ⟨3573541,3852758⟩,
  ⟨3573483,3852705⟩,
  ⟨3573425,3852651⟩,
  ⟨3573367,3852597⟩,
  ⟨3573309,3852544⟩,
  ⟨3573251,3852490⟩,
  ⟨3573193,3852437⟩,
  ⟨3573135,3852383⟩,
  ⟨3573077,3852330⟩,
  ⟨3573019,3852276⟩,
  ⟨3572961,3852223⟩,
  ⟨3572903,3852169⟩,
  ⟨3572845,3852116⟩,
  ⟨3572787,3852062⟩
]

theorem screenA247400Block09120_09152 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09120 screenA247400Boundary09152 screenA247400Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9120 screenA247400Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09152_09184 : List CellEndpoint := [
  ⟨3572729,3852009⟩,
  ⟨3572671,3851955⟩,
  ⟨3572613,3851902⟩,
  ⟨3572555,3851848⟩,
  ⟨3572497,3851795⟩,
  ⟨3572439,3851741⟩,
  ⟨3572381,3851688⟩,
  ⟨3572323,3851634⟩,
  ⟨3572266,3851581⟩,
  ⟨3572208,3851527⟩,
  ⟨3572150,3851474⟩,
  ⟨3572092,3851420⟩,
  ⟨3572034,3851367⟩,
  ⟨3571976,3851314⟩,
  ⟨3571918,3851260⟩,
  ⟨3571860,3851207⟩,
  ⟨3571802,3851153⟩,
  ⟨3571745,3851100⟩,
  ⟨3571687,3851046⟩,
  ⟨3571629,3850993⟩,
  ⟨3571571,3850940⟩,
  ⟨3571513,3850886⟩,
  ⟨3571455,3850833⟩,
  ⟨3571397,3850779⟩,
  ⟨3571340,3850726⟩,
  ⟨3571282,3850673⟩,
  ⟨3571224,3850619⟩,
  ⟨3571166,3850566⟩,
  ⟨3571108,3850513⟩,
  ⟨3571050,3850459⟩,
  ⟨3570993,3850406⟩,
  ⟨3570935,3850353⟩
]

theorem screenA247400Block09152_09184 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09152 screenA247400Boundary09184 screenA247400Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9152 screenA247400Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows09184_09216 : List CellEndpoint := [
  ⟨3570877,3850299⟩,
  ⟨3570819,3850246⟩,
  ⟨3570762,3850193⟩,
  ⟨3570704,3850139⟩,
  ⟨3570646,3850086⟩,
  ⟨3570588,3850033⟩,
  ⟨3570530,3849979⟩,
  ⟨3570473,3849926⟩,
  ⟨3570415,3849873⟩,
  ⟨3570357,3849819⟩,
  ⟨3570299,3849766⟩,
  ⟨3570242,3849713⟩,
  ⟨3570184,3849660⟩,
  ⟨3570126,3849606⟩,
  ⟨3570069,3849553⟩,
  ⟨3570011,3849500⟩,
  ⟨3569953,3849447⟩,
  ⟨3569895,3849393⟩,
  ⟨3569838,3849340⟩,
  ⟨3569780,3849287⟩,
  ⟨3569722,3849234⟩,
  ⟨3569665,3849180⟩,
  ⟨3569607,3849127⟩,
  ⟨3569549,3849074⟩,
  ⟨3569492,3849021⟩,
  ⟨3569434,3848967⟩,
  ⟨3569376,3848914⟩,
  ⟨3569319,3848861⟩,
  ⟨3569261,3848808⟩,
  ⟨3569203,3848755⟩,
  ⟨3569146,3848702⟩,
  ⟨3569088,3848648⟩
]

theorem screenA247400Block09184_09216 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09184 screenA247400Boundary09216 screenA247400Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 9184 screenA247400Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows08704_08768 : List CellEndpoint := screenA247400Rows08704_08736++screenA247400Rows08736_08768
theorem screenA247400Block08704_08768 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08704 screenA247400Boundary08768 screenA247400Rows08704_08768 :=
  screenA247400Block08704_08736.append screenA247400Block08736_08768

def screenA247400Rows08768_08832 : List CellEndpoint := screenA247400Rows08768_08800++screenA247400Rows08800_08832
theorem screenA247400Block08768_08832 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08768 screenA247400Boundary08832 screenA247400Rows08768_08832 :=
  screenA247400Block08768_08800.append screenA247400Block08800_08832

def screenA247400Rows08704_08832 : List CellEndpoint := screenA247400Rows08704_08768++screenA247400Rows08768_08832
theorem screenA247400Block08704_08832 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08704 screenA247400Boundary08832 screenA247400Rows08704_08832 :=
  screenA247400Block08704_08768.append screenA247400Block08768_08832

def screenA247400Rows08832_08896 : List CellEndpoint := screenA247400Rows08832_08864++screenA247400Rows08864_08896
theorem screenA247400Block08832_08896 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08832 screenA247400Boundary08896 screenA247400Rows08832_08896 :=
  screenA247400Block08832_08864.append screenA247400Block08864_08896

def screenA247400Rows08896_08960 : List CellEndpoint := screenA247400Rows08896_08928++screenA247400Rows08928_08960
theorem screenA247400Block08896_08960 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08896 screenA247400Boundary08960 screenA247400Rows08896_08960 :=
  screenA247400Block08896_08928.append screenA247400Block08928_08960

def screenA247400Rows08832_08960 : List CellEndpoint := screenA247400Rows08832_08896++screenA247400Rows08896_08960
theorem screenA247400Block08832_08960 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08832 screenA247400Boundary08960 screenA247400Rows08832_08960 :=
  screenA247400Block08832_08896.append screenA247400Block08896_08960

def screenA247400Rows08704_08960 : List CellEndpoint := screenA247400Rows08704_08832++screenA247400Rows08832_08960
theorem screenA247400Block08704_08960 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08704 screenA247400Boundary08960 screenA247400Rows08704_08960 :=
  screenA247400Block08704_08832.append screenA247400Block08832_08960

def screenA247400Rows08960_09024 : List CellEndpoint := screenA247400Rows08960_08992++screenA247400Rows08992_09024
theorem screenA247400Block08960_09024 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08960 screenA247400Boundary09024 screenA247400Rows08960_09024 :=
  screenA247400Block08960_08992.append screenA247400Block08992_09024

def screenA247400Rows09024_09088 : List CellEndpoint := screenA247400Rows09024_09056++screenA247400Rows09056_09088
theorem screenA247400Block09024_09088 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09024 screenA247400Boundary09088 screenA247400Rows09024_09088 :=
  screenA247400Block09024_09056.append screenA247400Block09056_09088

def screenA247400Rows08960_09088 : List CellEndpoint := screenA247400Rows08960_09024++screenA247400Rows09024_09088
theorem screenA247400Block08960_09088 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08960 screenA247400Boundary09088 screenA247400Rows08960_09088 :=
  screenA247400Block08960_09024.append screenA247400Block09024_09088

def screenA247400Rows09088_09152 : List CellEndpoint := screenA247400Rows09088_09120++screenA247400Rows09120_09152
theorem screenA247400Block09088_09152 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09088 screenA247400Boundary09152 screenA247400Rows09088_09152 :=
  screenA247400Block09088_09120.append screenA247400Block09120_09152

def screenA247400Rows09152_09216 : List CellEndpoint := screenA247400Rows09152_09184++screenA247400Rows09184_09216
theorem screenA247400Block09152_09216 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09152 screenA247400Boundary09216 screenA247400Rows09152_09216 :=
  screenA247400Block09152_09184.append screenA247400Block09184_09216

def screenA247400Rows09088_09216 : List CellEndpoint := screenA247400Rows09088_09152++screenA247400Rows09152_09216
theorem screenA247400Block09088_09216 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09088 screenA247400Boundary09216 screenA247400Rows09088_09216 :=
  screenA247400Block09088_09152.append screenA247400Block09152_09216

def screenA247400Rows08960_09216 : List CellEndpoint := screenA247400Rows08960_09088++screenA247400Rows09088_09216
theorem screenA247400Block08960_09216 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08960 screenA247400Boundary09216 screenA247400Rows08960_09216 :=
  screenA247400Block08960_09088.append screenA247400Block09088_09216

def screenA247400Rows08704_09216 : List CellEndpoint := screenA247400Rows08704_08960++screenA247400Rows08960_09216
theorem screenA247400Block08704_09216 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08704 screenA247400Boundary09216 screenA247400Rows08704_09216 :=
  screenA247400Block08704_08960.append screenA247400Block08960_09216

end V8.RealModel.ScreenGrid
