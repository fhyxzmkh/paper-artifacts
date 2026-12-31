import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows06656_06688 : List CellEndpoint := [
  ⟨3939655,4195890⟩,
  ⟨3939583,4195822⟩,
  ⟨3939510,4195754⟩,
  ⟨3939438,4195686⟩,
  ⟨3939366,4195618⟩,
  ⟨3939294,4195550⟩,
  ⟨3939222,4195482⟩,
  ⟨3939150,4195414⟩,
  ⟨3939077,4195346⟩,
  ⟨3939005,4195278⟩,
  ⟨3938933,4195210⟩,
  ⟨3938861,4195142⟩,
  ⟨3938789,4195074⟩,
  ⟨3938717,4195006⟩,
  ⟨3938645,4194938⟩,
  ⟨3938573,4194870⟩,
  ⟨3938501,4194802⟩,
  ⟨3938429,4194734⟩,
  ⟨3938357,4194666⟩,
  ⟨3938285,4194598⟩,
  ⟨3938213,4194530⟩,
  ⟨3938141,4194462⟩,
  ⟨3938069,4194395⟩,
  ⟨3937997,4194327⟩,
  ⟨3937925,4194259⟩,
  ⟨3937853,4194191⟩,
  ⟨3937781,4194123⟩,
  ⟨3937709,4194055⟩,
  ⟨3937637,4193987⟩,
  ⟨3937565,4193920⟩,
  ⟨3937493,4193852⟩,
  ⟨3937421,4193784⟩
]

theorem screenA537900Block06656_06688 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06656 screenA537900Boundary06688 screenA537900Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6656 screenA537900Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06688_06720 : List CellEndpoint := [
  ⟨3937349,4193716⟩,
  ⟨3937277,4193648⟩,
  ⟨3937205,4193580⟩,
  ⟨3937134,4193513⟩,
  ⟨3937062,4193445⟩,
  ⟨3936990,4193377⟩,
  ⟨3936918,4193309⟩,
  ⟨3936846,4193242⟩,
  ⟨3936774,4193174⟩,
  ⟨3936703,4193106⟩,
  ⟨3936631,4193039⟩,
  ⟨3936559,4192971⟩,
  ⟨3936487,4192903⟩,
  ⟨3936415,4192835⟩,
  ⟨3936344,4192768⟩,
  ⟨3936272,4192700⟩,
  ⟨3936200,4192632⟩,
  ⟨3936128,4192565⟩,
  ⟨3936057,4192497⟩,
  ⟨3935985,4192430⟩,
  ⟨3935913,4192362⟩,
  ⟨3935842,4192294⟩,
  ⟨3935770,4192227⟩,
  ⟨3935698,4192159⟩,
  ⟨3935626,4192091⟩,
  ⟨3935555,4192024⟩,
  ⟨3935483,4191956⟩,
  ⟨3935412,4191889⟩,
  ⟨3935340,4191821⟩,
  ⟨3935268,4191754⟩,
  ⟨3935197,4191686⟩,
  ⟨3935125,4191619⟩
]

theorem screenA537900Block06688_06720 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06688 screenA537900Boundary06720 screenA537900Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6688 screenA537900Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06720_06752 : List CellEndpoint := [
  ⟨3935053,4191551⟩,
  ⟨3934982,4191484⟩,
  ⟨3934910,4191416⟩,
  ⟨3934839,4191349⟩,
  ⟨3934767,4191281⟩,
  ⟨3934696,4191214⟩,
  ⟨3934624,4191146⟩,
  ⟨3934552,4191079⟩,
  ⟨3934481,4191011⟩,
  ⟨3934409,4190944⟩,
  ⟨3934338,4190876⟩,
  ⟨3934266,4190809⟩,
  ⟨3934195,4190742⟩,
  ⟨3934123,4190674⟩,
  ⟨3934052,4190607⟩,
  ⟨3933980,4190539⟩,
  ⟨3933909,4190472⟩,
  ⟨3933838,4190405⟩,
  ⟨3933766,4190337⟩,
  ⟨3933695,4190270⟩,
  ⟨3933623,4190203⟩,
  ⟨3933552,4190135⟩,
  ⟨3933480,4190068⟩,
  ⟨3933409,4190001⟩,
  ⟨3933338,4189933⟩,
  ⟨3933266,4189866⟩,
  ⟨3933195,4189799⟩,
  ⟨3933124,4189732⟩,
  ⟨3933052,4189664⟩,
  ⟨3932981,4189597⟩,
  ⟨3932910,4189530⟩,
  ⟨3932838,4189463⟩
]

theorem screenA537900Block06720_06752 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06720 screenA537900Boundary06752 screenA537900Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6720 screenA537900Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06752_06784 : List CellEndpoint := [
  ⟨3932767,4189395⟩,
  ⟨3932696,4189328⟩,
  ⟨3932624,4189261⟩,
  ⟨3932553,4189194⟩,
  ⟨3932482,4189127⟩,
  ⟨3932411,4189059⟩,
  ⟨3932339,4188992⟩,
  ⟨3932268,4188925⟩,
  ⟨3932197,4188858⟩,
  ⟨3932126,4188791⟩,
  ⟨3932054,4188724⟩,
  ⟨3931983,4188657⟩,
  ⟨3931912,4188589⟩,
  ⟨3931841,4188522⟩,
  ⟨3931770,4188455⟩,
  ⟨3931698,4188388⟩,
  ⟨3931627,4188321⟩,
  ⟨3931556,4188254⟩,
  ⟨3931485,4188187⟩,
  ⟨3931414,4188120⟩,
  ⟨3931343,4188053⟩,
  ⟨3931272,4187986⟩,
  ⟨3931201,4187919⟩,
  ⟨3931130,4187852⟩,
  ⟨3931058,4187785⟩,
  ⟨3930987,4187718⟩,
  ⟨3930916,4187651⟩,
  ⟨3930845,4187584⟩,
  ⟨3930774,4187517⟩,
  ⟨3930703,4187450⟩,
  ⟨3930632,4187383⟩,
  ⟨3930561,4187316⟩
]

theorem screenA537900Block06752_06784 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06752 screenA537900Boundary06784 screenA537900Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6752 screenA537900Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06784_06816 : List CellEndpoint := [
  ⟨3930490,4187249⟩,
  ⟨3930419,4187182⟩,
  ⟨3930348,4187115⟩,
  ⟨3930277,4187048⟩,
  ⟨3930206,4186981⟩,
  ⟨3930135,4186914⟩,
  ⟨3930064,4186847⟩,
  ⟨3929993,4186781⟩,
  ⟨3929922,4186714⟩,
  ⟨3929851,4186647⟩,
  ⟨3929781,4186580⟩,
  ⟨3929710,4186513⟩,
  ⟨3929639,4186446⟩,
  ⟨3929568,4186380⟩,
  ⟨3929497,4186313⟩,
  ⟨3929426,4186246⟩,
  ⟨3929355,4186179⟩,
  ⟨3929284,4186112⟩,
  ⟨3929214,4186046⟩,
  ⟨3929143,4185979⟩,
  ⟨3929072,4185912⟩,
  ⟨3929001,4185845⟩,
  ⟨3928930,4185778⟩,
  ⟨3928859,4185712⟩,
  ⟨3928789,4185645⟩,
  ⟨3928718,4185578⟩,
  ⟨3928647,4185512⟩,
  ⟨3928576,4185445⟩,
  ⟨3928506,4185378⟩,
  ⟨3928435,4185312⟩,
  ⟨3928364,4185245⟩,
  ⟨3928293,4185178⟩
]

theorem screenA537900Block06784_06816 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06784 screenA537900Boundary06816 screenA537900Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6784 screenA537900Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06816_06848 : List CellEndpoint := [
  ⟨3928223,4185112⟩,
  ⟨3928152,4185045⟩,
  ⟨3928081,4184978⟩,
  ⟨3928011,4184912⟩,
  ⟨3927940,4184845⟩,
  ⟨3927869,4184778⟩,
  ⟨3927799,4184712⟩,
  ⟨3927728,4184645⟩,
  ⟨3927657,4184579⟩,
  ⟨3927587,4184512⟩,
  ⟨3927516,4184445⟩,
  ⟨3927445,4184379⟩,
  ⟨3927375,4184312⟩,
  ⟨3927304,4184246⟩,
  ⟨3927234,4184179⟩,
  ⟨3927163,4184113⟩,
  ⟨3927092,4184046⟩,
  ⟨3927022,4183980⟩,
  ⟨3926951,4183913⟩,
  ⟨3926881,4183847⟩,
  ⟨3926810,4183780⟩,
  ⟨3926740,4183714⟩,
  ⟨3926669,4183647⟩,
  ⟨3926599,4183581⟩,
  ⟨3926528,4183514⟩,
  ⟨3926458,4183448⟩,
  ⟨3926387,4183382⟩,
  ⟨3926317,4183315⟩,
  ⟨3926246,4183249⟩,
  ⟨3926176,4183182⟩,
  ⟨3926105,4183116⟩,
  ⟨3926035,4183050⟩
]

theorem screenA537900Block06816_06848 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06816 screenA537900Boundary06848 screenA537900Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6816 screenA537900Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06848_06880 : List CellEndpoint := [
  ⟨3925965,4182983⟩,
  ⟨3925894,4182917⟩,
  ⟨3925824,4182850⟩,
  ⟨3925753,4182784⟩,
  ⟨3925683,4182718⟩,
  ⟨3925613,4182651⟩,
  ⟨3925542,4182585⟩,
  ⟨3925472,4182519⟩,
  ⟨3925401,4182452⟩,
  ⟨3925331,4182386⟩,
  ⟨3925261,4182320⟩,
  ⟨3925190,4182254⟩,
  ⟨3925120,4182187⟩,
  ⟨3925050,4182121⟩,
  ⟨3924979,4182055⟩,
  ⟨3924909,4181989⟩,
  ⟨3924839,4181922⟩,
  ⟨3924769,4181856⟩,
  ⟨3924698,4181790⟩,
  ⟨3924628,4181724⟩,
  ⟨3924558,4181657⟩,
  ⟨3924488,4181591⟩,
  ⟨3924417,4181525⟩,
  ⟨3924347,4181459⟩,
  ⟨3924277,4181393⟩,
  ⟨3924207,4181327⟩,
  ⟨3924136,4181260⟩,
  ⟨3924066,4181194⟩,
  ⟨3923996,4181128⟩,
  ⟨3923926,4181062⟩,
  ⟨3923856,4180996⟩,
  ⟨3923786,4180930⟩
]

theorem screenA537900Block06848_06880 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06848 screenA537900Boundary06880 screenA537900Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6848 screenA537900Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06880_06912 : List CellEndpoint := [
  ⟨3923715,4180864⟩,
  ⟨3923645,4180798⟩,
  ⟨3923575,4180732⟩,
  ⟨3923505,4180666⟩,
  ⟨3923435,4180599⟩,
  ⟨3923365,4180533⟩,
  ⟨3923295,4180467⟩,
  ⟨3923225,4180401⟩,
  ⟨3923155,4180335⟩,
  ⟨3923085,4180269⟩,
  ⟨3923015,4180203⟩,
  ⟨3922945,4180137⟩,
  ⟨3922874,4180071⟩,
  ⟨3922804,4180005⟩,
  ⟨3922734,4179939⟩,
  ⟨3922664,4179873⟩,
  ⟨3922594,4179807⟩,
  ⟨3922524,4179741⟩,
  ⟨3922454,4179675⟩,
  ⟨3922384,4179610⟩,
  ⟨3922315,4179544⟩,
  ⟨3922245,4179478⟩,
  ⟨3922175,4179412⟩,
  ⟨3922105,4179346⟩,
  ⟨3922035,4179280⟩,
  ⟨3921965,4179214⟩,
  ⟨3921895,4179148⟩,
  ⟨3921825,4179082⟩,
  ⟨3921755,4179017⟩,
  ⟨3921685,4178951⟩,
  ⟨3921615,4178885⟩,
  ⟨3921546,4178819⟩
]

theorem screenA537900Block06880_06912 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06880 screenA537900Boundary06912 screenA537900Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6880 screenA537900Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06912_06944 : List CellEndpoint := [
  ⟨3921476,4178753⟩,
  ⟨3921406,4178687⟩,
  ⟨3921336,4178622⟩,
  ⟨3921266,4178556⟩,
  ⟨3921196,4178490⟩,
  ⟨3921127,4178424⟩,
  ⟨3921057,4178358⟩,
  ⟨3920987,4178293⟩,
  ⟨3920917,4178227⟩,
  ⟨3920847,4178161⟩,
  ⟨3920778,4178095⟩,
  ⟨3920708,4178030⟩,
  ⟨3920638,4177964⟩,
  ⟨3920568,4177898⟩,
  ⟨3920499,4177833⟩,
  ⟨3920429,4177767⟩,
  ⟨3920359,4177701⟩,
  ⟨3920290,4177636⟩,
  ⟨3920220,4177570⟩,
  ⟨3920150,4177504⟩,
  ⟨3920080,4177439⟩,
  ⟨3920011,4177373⟩,
  ⟨3919941,4177307⟩,
  ⟨3919871,4177242⟩,
  ⟨3919802,4177176⟩,
  ⟨3919732,4177110⟩,
  ⟨3919663,4177045⟩,
  ⟨3919593,4176979⟩,
  ⟨3919523,4176914⟩,
  ⟨3919454,4176848⟩,
  ⟨3919384,4176783⟩,
  ⟨3919315,4176717⟩
]

theorem screenA537900Block06912_06944 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06912 screenA537900Boundary06944 screenA537900Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6912 screenA537900Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06944_06976 : List CellEndpoint := [
  ⟨3919245,4176651⟩,
  ⟨3919175,4176586⟩,
  ⟨3919106,4176520⟩,
  ⟨3919036,4176455⟩,
  ⟨3918967,4176389⟩,
  ⟨3918897,4176324⟩,
  ⟨3918828,4176258⟩,
  ⟨3918758,4176193⟩,
  ⟨3918689,4176127⟩,
  ⟨3918619,4176062⟩,
  ⟨3918550,4175996⟩,
  ⟨3918480,4175931⟩,
  ⟨3918411,4175866⟩,
  ⟨3918341,4175800⟩,
  ⟨3918272,4175735⟩,
  ⟨3918202,4175669⟩,
  ⟨3918133,4175604⟩,
  ⟨3918063,4175538⟩,
  ⟨3917994,4175473⟩,
  ⟨3917925,4175408⟩,
  ⟨3917855,4175342⟩,
  ⟨3917786,4175277⟩,
  ⟨3917716,4175212⟩,
  ⟨3917647,4175146⟩,
  ⟨3917578,4175081⟩,
  ⟨3917508,4175015⟩,
  ⟨3917439,4174950⟩,
  ⟨3917370,4174885⟩,
  ⟨3917300,4174820⟩,
  ⟨3917231,4174754⟩,
  ⟨3917162,4174689⟩,
  ⟨3917092,4174624⟩
]

theorem screenA537900Block06944_06976 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06944 screenA537900Boundary06976 screenA537900Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6944 screenA537900Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06976_07008 : List CellEndpoint := [
  ⟨3917023,4174558⟩,
  ⟨3916954,4174493⟩,
  ⟨3916884,4174428⟩,
  ⟨3916815,4174363⟩,
  ⟨3916746,4174297⟩,
  ⟨3916677,4174232⟩,
  ⟨3916607,4174167⟩,
  ⟨3916538,4174102⟩,
  ⟨3916469,4174036⟩,
  ⟨3916400,4173971⟩,
  ⟨3916331,4173906⟩,
  ⟨3916261,4173841⟩,
  ⟨3916192,4173776⟩,
  ⟨3916123,4173711⟩,
  ⟨3916054,4173645⟩,
  ⟨3915985,4173580⟩,
  ⟨3915915,4173515⟩,
  ⟨3915846,4173450⟩,
  ⟨3915777,4173385⟩,
  ⟨3915708,4173320⟩,
  ⟨3915639,4173255⟩,
  ⟨3915570,4173189⟩,
  ⟨3915501,4173124⟩,
  ⟨3915432,4173059⟩,
  ⟨3915362,4172994⟩,
  ⟨3915293,4172929⟩,
  ⟨3915224,4172864⟩,
  ⟨3915155,4172799⟩,
  ⟨3915086,4172734⟩,
  ⟨3915017,4172669⟩,
  ⟨3914948,4172604⟩,
  ⟨3914879,4172539⟩
]

theorem screenA537900Block06976_07008 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06976 screenA537900Boundary07008 screenA537900Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 6976 screenA537900Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07008_07040 : List CellEndpoint := [
  ⟨3914810,4172474⟩,
  ⟨3914741,4172409⟩,
  ⟨3914672,4172344⟩,
  ⟨3914603,4172279⟩,
  ⟨3914534,4172214⟩,
  ⟨3914465,4172149⟩,
  ⟨3914396,4172084⟩,
  ⟨3914327,4172019⟩,
  ⟨3914258,4171954⟩,
  ⟨3914189,4171889⟩,
  ⟨3914120,4171824⟩,
  ⟨3914051,4171759⟩,
  ⟨3913982,4171694⟩,
  ⟨3913914,4171630⟩,
  ⟨3913845,4171565⟩,
  ⟨3913776,4171500⟩,
  ⟨3913707,4171435⟩,
  ⟨3913638,4171370⟩,
  ⟨3913569,4171305⟩,
  ⟨3913500,4171240⟩,
  ⟨3913431,4171175⟩,
  ⟨3913363,4171111⟩,
  ⟨3913294,4171046⟩,
  ⟨3913225,4170981⟩,
  ⟨3913156,4170916⟩,
  ⟨3913087,4170851⟩,
  ⟨3913019,4170787⟩,
  ⟨3912950,4170722⟩,
  ⟨3912881,4170657⟩,
  ⟨3912812,4170592⟩,
  ⟨3912743,4170528⟩,
  ⟨3912675,4170463⟩
]

theorem screenA537900Block07008_07040 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07008 screenA537900Boundary07040 screenA537900Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7008 screenA537900Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07040_07072 : List CellEndpoint := [
  ⟨3912606,4170398⟩,
  ⟨3912537,4170333⟩,
  ⟨3912468,4170269⟩,
  ⟨3912400,4170204⟩,
  ⟨3912331,4170139⟩,
  ⟨3912262,4170074⟩,
  ⟨3912194,4170010⟩,
  ⟨3912125,4169945⟩,
  ⟨3912056,4169880⟩,
  ⟨3911988,4169816⟩,
  ⟨3911919,4169751⟩,
  ⟨3911850,4169686⟩,
  ⟨3911782,4169622⟩,
  ⟨3911713,4169557⟩,
  ⟨3911644,4169493⟩,
  ⟨3911576,4169428⟩,
  ⟨3911507,4169363⟩,
  ⟨3911439,4169299⟩,
  ⟨3911370,4169234⟩,
  ⟨3911301,4169170⟩,
  ⟨3911233,4169105⟩,
  ⟨3911164,4169040⟩,
  ⟨3911096,4168976⟩,
  ⟨3911027,4168911⟩,
  ⟨3910959,4168847⟩,
  ⟨3910890,4168782⟩,
  ⟨3910821,4168718⟩,
  ⟨3910753,4168653⟩,
  ⟨3910684,4168589⟩,
  ⟨3910616,4168524⟩,
  ⟨3910547,4168460⟩,
  ⟨3910479,4168395⟩
]

theorem screenA537900Block07040_07072 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07040 screenA537900Boundary07072 screenA537900Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7040 screenA537900Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07072_07104 : List CellEndpoint := [
  ⟨3910410,4168331⟩,
  ⟨3910342,4168266⟩,
  ⟨3910274,4168202⟩,
  ⟨3910205,4168137⟩,
  ⟨3910137,4168073⟩,
  ⟨3910068,4168008⟩,
  ⟨3910000,4167944⟩,
  ⟨3909931,4167880⟩,
  ⟨3909863,4167815⟩,
  ⟨3909795,4167751⟩,
  ⟨3909726,4167686⟩,
  ⟨3909658,4167622⟩,
  ⟨3909589,4167558⟩,
  ⟨3909521,4167493⟩,
  ⟨3909453,4167429⟩,
  ⟨3909384,4167364⟩,
  ⟨3909316,4167300⟩,
  ⟨3909248,4167236⟩,
  ⟨3909179,4167171⟩,
  ⟨3909111,4167107⟩,
  ⟨3909043,4167043⟩,
  ⟨3908974,4166978⟩,
  ⟨3908906,4166914⟩,
  ⟨3908838,4166850⟩,
  ⟨3908770,4166786⟩,
  ⟨3908701,4166721⟩,
  ⟨3908633,4166657⟩,
  ⟨3908565,4166593⟩,
  ⟨3908497,4166529⟩,
  ⟨3908428,4166464⟩,
  ⟨3908360,4166400⟩,
  ⟨3908292,4166336⟩
]

theorem screenA537900Block07072_07104 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07072 screenA537900Boundary07104 screenA537900Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7072 screenA537900Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07104_07136 : List CellEndpoint := [
  ⟨3908224,4166272⟩,
  ⟨3908155,4166207⟩,
  ⟨3908087,4166143⟩,
  ⟨3908019,4166079⟩,
  ⟨3907951,4166015⟩,
  ⟨3907883,4165951⟩,
  ⟨3907815,4165887⟩,
  ⟨3907746,4165822⟩,
  ⟨3907678,4165758⟩,
  ⟨3907610,4165694⟩,
  ⟨3907542,4165630⟩,
  ⟨3907474,4165566⟩,
  ⟨3907406,4165502⟩,
  ⟨3907338,4165438⟩,
  ⟨3907270,4165373⟩,
  ⟨3907201,4165309⟩,
  ⟨3907133,4165245⟩,
  ⟨3907065,4165181⟩,
  ⟨3906997,4165117⟩,
  ⟨3906929,4165053⟩,
  ⟨3906861,4164989⟩,
  ⟨3906793,4164925⟩,
  ⟨3906725,4164861⟩,
  ⟨3906657,4164797⟩,
  ⟨3906589,4164733⟩,
  ⟨3906521,4164669⟩,
  ⟨3906453,4164605⟩,
  ⟨3906385,4164541⟩,
  ⟨3906317,4164477⟩,
  ⟨3906249,4164413⟩,
  ⟨3906181,4164349⟩,
  ⟨3906113,4164285⟩
]

theorem screenA537900Block07104_07136 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07104 screenA537900Boundary07136 screenA537900Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7104 screenA537900Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07136_07168 : List CellEndpoint := [
  ⟨3906045,4164221⟩,
  ⟨3905977,4164157⟩,
  ⟨3905910,4164093⟩,
  ⟨3905842,4164029⟩,
  ⟨3905774,4163965⟩,
  ⟨3905706,4163901⟩,
  ⟨3905638,4163837⟩,
  ⟨3905570,4163774⟩,
  ⟨3905502,4163710⟩,
  ⟨3905434,4163646⟩,
  ⟨3905366,4163582⟩,
  ⟨3905299,4163518⟩,
  ⟨3905231,4163454⟩,
  ⟨3905163,4163390⟩,
  ⟨3905095,4163326⟩,
  ⟨3905027,4163263⟩,
  ⟨3904959,4163199⟩,
  ⟨3904892,4163135⟩,
  ⟨3904824,4163071⟩,
  ⟨3904756,4163007⟩,
  ⟨3904688,4162944⟩,
  ⟨3904620,4162880⟩,
  ⟨3904553,4162816⟩,
  ⟨3904485,4162752⟩,
  ⟨3904417,4162688⟩,
  ⟨3904349,4162625⟩,
  ⟨3904282,4162561⟩,
  ⟨3904214,4162497⟩,
  ⟨3904146,4162433⟩,
  ⟨3904079,4162370⟩,
  ⟨3904011,4162306⟩,
  ⟨3903943,4162242⟩
]

theorem screenA537900Block07136_07168 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07136 screenA537900Boundary07168 screenA537900Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7136 screenA537900Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows06656_06720 : List CellEndpoint := screenA537900Rows06656_06688++screenA537900Rows06688_06720
theorem screenA537900Block06656_06720 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06656 screenA537900Boundary06720 screenA537900Rows06656_06720 :=
  screenA537900Block06656_06688.append screenA537900Block06688_06720

def screenA537900Rows06720_06784 : List CellEndpoint := screenA537900Rows06720_06752++screenA537900Rows06752_06784
theorem screenA537900Block06720_06784 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06720 screenA537900Boundary06784 screenA537900Rows06720_06784 :=
  screenA537900Block06720_06752.append screenA537900Block06752_06784

def screenA537900Rows06656_06784 : List CellEndpoint := screenA537900Rows06656_06720++screenA537900Rows06720_06784
theorem screenA537900Block06656_06784 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06656 screenA537900Boundary06784 screenA537900Rows06656_06784 :=
  screenA537900Block06656_06720.append screenA537900Block06720_06784

def screenA537900Rows06784_06848 : List CellEndpoint := screenA537900Rows06784_06816++screenA537900Rows06816_06848
theorem screenA537900Block06784_06848 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06784 screenA537900Boundary06848 screenA537900Rows06784_06848 :=
  screenA537900Block06784_06816.append screenA537900Block06816_06848

def screenA537900Rows06848_06912 : List CellEndpoint := screenA537900Rows06848_06880++screenA537900Rows06880_06912
theorem screenA537900Block06848_06912 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06848 screenA537900Boundary06912 screenA537900Rows06848_06912 :=
  screenA537900Block06848_06880.append screenA537900Block06880_06912

def screenA537900Rows06784_06912 : List CellEndpoint := screenA537900Rows06784_06848++screenA537900Rows06848_06912
theorem screenA537900Block06784_06912 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06784 screenA537900Boundary06912 screenA537900Rows06784_06912 :=
  screenA537900Block06784_06848.append screenA537900Block06848_06912

def screenA537900Rows06656_06912 : List CellEndpoint := screenA537900Rows06656_06784++screenA537900Rows06784_06912
theorem screenA537900Block06656_06912 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06656 screenA537900Boundary06912 screenA537900Rows06656_06912 :=
  screenA537900Block06656_06784.append screenA537900Block06784_06912

def screenA537900Rows06912_06976 : List CellEndpoint := screenA537900Rows06912_06944++screenA537900Rows06944_06976
theorem screenA537900Block06912_06976 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06912 screenA537900Boundary06976 screenA537900Rows06912_06976 :=
  screenA537900Block06912_06944.append screenA537900Block06944_06976

def screenA537900Rows06976_07040 : List CellEndpoint := screenA537900Rows06976_07008++screenA537900Rows07008_07040
theorem screenA537900Block06976_07040 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06976 screenA537900Boundary07040 screenA537900Rows06976_07040 :=
  screenA537900Block06976_07008.append screenA537900Block07008_07040

def screenA537900Rows06912_07040 : List CellEndpoint := screenA537900Rows06912_06976++screenA537900Rows06976_07040
theorem screenA537900Block06912_07040 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06912 screenA537900Boundary07040 screenA537900Rows06912_07040 :=
  screenA537900Block06912_06976.append screenA537900Block06976_07040

def screenA537900Rows07040_07104 : List CellEndpoint := screenA537900Rows07040_07072++screenA537900Rows07072_07104
theorem screenA537900Block07040_07104 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07040 screenA537900Boundary07104 screenA537900Rows07040_07104 :=
  screenA537900Block07040_07072.append screenA537900Block07072_07104

def screenA537900Rows07104_07168 : List CellEndpoint := screenA537900Rows07104_07136++screenA537900Rows07136_07168
theorem screenA537900Block07104_07168 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07104 screenA537900Boundary07168 screenA537900Rows07104_07168 :=
  screenA537900Block07104_07136.append screenA537900Block07136_07168

def screenA537900Rows07040_07168 : List CellEndpoint := screenA537900Rows07040_07104++screenA537900Rows07104_07168
theorem screenA537900Block07040_07168 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07040 screenA537900Boundary07168 screenA537900Rows07040_07168 :=
  screenA537900Block07040_07104.append screenA537900Block07104_07168

def screenA537900Rows06912_07168 : List CellEndpoint := screenA537900Rows06912_07040++screenA537900Rows07040_07168
theorem screenA537900Block06912_07168 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06912 screenA537900Boundary07168 screenA537900Rows06912_07168 :=
  screenA537900Block06912_07040.append screenA537900Block07040_07168

def screenA537900Rows06656_07168 : List CellEndpoint := screenA537900Rows06656_06912++screenA537900Rows06912_07168
theorem screenA537900Block06656_07168 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06656 screenA537900Boundary07168 screenA537900Rows06656_07168 :=
  screenA537900Block06656_06912.append screenA537900Block06912_07168

end V8.RealModel.ScreenGrid
