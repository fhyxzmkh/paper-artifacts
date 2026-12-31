import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows12800_12832 : List CellEndpoint := [
  ⟨3251836,3559427⟩,
  ⟨3251789,3559386⟩,
  ⟨3251743,3559345⟩,
  ⟨3251697,3559304⟩,
  ⟨3251650,3559263⟩,
  ⟨3251604,3559222⟩,
  ⟨3251557,3559181⟩,
  ⟨3251511,3559140⟩,
  ⟨3251465,3559099⟩,
  ⟨3251418,3559058⟩,
  ⟨3251372,3559017⟩,
  ⟨3251326,3558976⟩,
  ⟨3251279,3558935⟩,
  ⟨3251233,3558894⟩,
  ⟨3251187,3558853⟩,
  ⟨3251140,3558812⟩,
  ⟨3251094,3558771⟩,
  ⟨3251048,3558730⟩,
  ⟨3251001,3558689⟩,
  ⟨3250955,3558648⟩,
  ⟨3250909,3558607⟩,
  ⟨3250862,3558566⟩,
  ⟨3250816,3558525⟩,
  ⟨3250770,3558484⟩,
  ⟨3250723,3558443⟩,
  ⟨3250677,3558402⟩,
  ⟨3250631,3558361⟩,
  ⟨3250584,3558320⟩,
  ⟨3250538,3558279⟩,
  ⟨3250492,3558238⟩,
  ⟨3250445,3558197⟩,
  ⟨3250399,3558156⟩
]

theorem screenA156000Block12800_12832 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12800 screenA156000Boundary12832 screenA156000Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12800 screenA156000Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12832_12864 : List CellEndpoint := [
  ⟨3250353,3558115⟩,
  ⟨3250306,3558074⟩,
  ⟨3250260,3558033⟩,
  ⟨3250214,3557992⟩,
  ⟨3250168,3557951⟩,
  ⟨3250121,3557910⟩,
  ⟨3250075,3557870⟩,
  ⟨3250029,3557829⟩,
  ⟨3249982,3557788⟩,
  ⟨3249936,3557747⟩,
  ⟨3249890,3557706⟩,
  ⟨3249844,3557665⟩,
  ⟨3249797,3557624⟩,
  ⟨3249751,3557583⟩,
  ⟨3249705,3557542⟩,
  ⟨3249659,3557501⟩,
  ⟨3249612,3557460⟩,
  ⟨3249566,3557419⟩,
  ⟨3249520,3557379⟩,
  ⟨3249474,3557338⟩,
  ⟨3249427,3557297⟩,
  ⟨3249381,3557256⟩,
  ⟨3249335,3557215⟩,
  ⟨3249289,3557174⟩,
  ⟨3249242,3557133⟩,
  ⟨3249196,3557092⟩,
  ⟨3249150,3557051⟩,
  ⟨3249104,3557011⟩,
  ⟨3249058,3556970⟩,
  ⟨3249011,3556929⟩,
  ⟨3248965,3556888⟩,
  ⟨3248919,3556847⟩
]

theorem screenA156000Block12832_12864 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12832 screenA156000Boundary12864 screenA156000Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12832 screenA156000Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12864_12896 : List CellEndpoint := [
  ⟨3248873,3556806⟩,
  ⟨3248826,3556765⟩,
  ⟨3248780,3556725⟩,
  ⟨3248734,3556684⟩,
  ⟨3248688,3556643⟩,
  ⟨3248642,3556602⟩,
  ⟨3248595,3556561⟩,
  ⟨3248549,3556520⟩,
  ⟨3248503,3556479⟩,
  ⟨3248457,3556439⟩,
  ⟨3248411,3556398⟩,
  ⟨3248365,3556357⟩,
  ⟨3248318,3556316⟩,
  ⟨3248272,3556275⟩,
  ⟨3248226,3556234⟩,
  ⟨3248180,3556194⟩,
  ⟨3248134,3556153⟩,
  ⟨3248088,3556112⟩,
  ⟨3248041,3556071⟩,
  ⟨3247995,3556030⟩,
  ⟨3247949,3555990⟩,
  ⟨3247903,3555949⟩,
  ⟨3247857,3555908⟩,
  ⟨3247811,3555867⟩,
  ⟨3247764,3555826⟩,
  ⟨3247718,3555786⟩,
  ⟨3247672,3555745⟩,
  ⟨3247626,3555704⟩,
  ⟨3247580,3555663⟩,
  ⟨3247534,3555622⟩,
  ⟨3247488,3555582⟩,
  ⟨3247442,3555541⟩
]

theorem screenA156000Block12864_12896 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12864 screenA156000Boundary12896 screenA156000Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12864 screenA156000Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12896_12928 : List CellEndpoint := [
  ⟨3247395,3555500⟩,
  ⟨3247349,3555459⟩,
  ⟨3247303,3555419⟩,
  ⟨3247257,3555378⟩,
  ⟨3247211,3555337⟩,
  ⟨3247165,3555296⟩,
  ⟨3247119,3555256⟩,
  ⟨3247073,3555215⟩,
  ⟨3247027,3555174⟩,
  ⟨3246980,3555133⟩,
  ⟨3246934,3555093⟩,
  ⟨3246888,3555052⟩,
  ⟨3246842,3555011⟩,
  ⟨3246796,3554970⟩,
  ⟨3246750,3554930⟩,
  ⟨3246704,3554889⟩,
  ⟨3246658,3554848⟩,
  ⟨3246612,3554807⟩,
  ⟨3246566,3554767⟩,
  ⟨3246520,3554726⟩,
  ⟨3246473,3554685⟩,
  ⟨3246427,3554645⟩,
  ⟨3246381,3554604⟩,
  ⟨3246335,3554563⟩,
  ⟨3246289,3554522⟩,
  ⟨3246243,3554482⟩,
  ⟨3246197,3554441⟩,
  ⟨3246151,3554400⟩,
  ⟨3246105,3554360⟩,
  ⟨3246059,3554319⟩,
  ⟨3246013,3554278⟩,
  ⟨3245967,3554238⟩
]

theorem screenA156000Block12896_12928 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12896 screenA156000Boundary12928 screenA156000Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12896 screenA156000Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12928_12960 : List CellEndpoint := [
  ⟨3245921,3554197⟩,
  ⟨3245875,3554156⟩,
  ⟨3245829,3554115⟩,
  ⟨3245783,3554075⟩,
  ⟨3245737,3554034⟩,
  ⟨3245691,3553993⟩,
  ⟨3245645,3553953⟩,
  ⟨3245598,3553912⟩,
  ⟨3245552,3553871⟩,
  ⟨3245506,3553831⟩,
  ⟨3245460,3553790⟩,
  ⟨3245414,3553749⟩,
  ⟨3245368,3553709⟩,
  ⟨3245322,3553668⟩,
  ⟨3245276,3553628⟩,
  ⟨3245230,3553587⟩,
  ⟨3245184,3553546⟩,
  ⟨3245138,3553506⟩,
  ⟨3245092,3553465⟩,
  ⟨3245046,3553424⟩,
  ⟨3245000,3553384⟩,
  ⟨3244954,3553343⟩,
  ⟨3244908,3553302⟩,
  ⟨3244862,3553262⟩,
  ⟨3244816,3553221⟩,
  ⟨3244771,3553181⟩,
  ⟨3244725,3553140⟩,
  ⟨3244679,3553099⟩,
  ⟨3244633,3553059⟩,
  ⟨3244587,3553018⟩,
  ⟨3244541,3552978⟩,
  ⟨3244495,3552937⟩
]

theorem screenA156000Block12928_12960 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12928 screenA156000Boundary12960 screenA156000Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12928 screenA156000Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12960_12992 : List CellEndpoint := [
  ⟨3244449,3552896⟩,
  ⟨3244403,3552856⟩,
  ⟨3244357,3552815⟩,
  ⟨3244311,3552775⟩,
  ⟨3244265,3552734⟩,
  ⟨3244219,3552693⟩,
  ⟨3244173,3552653⟩,
  ⟨3244127,3552612⟩,
  ⟨3244081,3552572⟩,
  ⟨3244035,3552531⟩,
  ⟨3243989,3552491⟩,
  ⟨3243943,3552450⟩,
  ⟨3243898,3552409⟩,
  ⟨3243852,3552369⟩,
  ⟨3243806,3552328⟩,
  ⟨3243760,3552288⟩,
  ⟨3243714,3552247⟩,
  ⟨3243668,3552207⟩,
  ⟨3243622,3552166⟩,
  ⟨3243576,3552125⟩,
  ⟨3243530,3552085⟩,
  ⟨3243484,3552044⟩,
  ⟨3243438,3552004⟩,
  ⟨3243393,3551963⟩,
  ⟨3243347,3551923⟩,
  ⟨3243301,3551882⟩,
  ⟨3243255,3551842⟩,
  ⟨3243209,3551801⟩,
  ⟨3243163,3551761⟩,
  ⟨3243117,3551720⟩,
  ⟨3243071,3551680⟩,
  ⟨3243026,3551639⟩
]

theorem screenA156000Block12960_12992 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12960 screenA156000Boundary12992 screenA156000Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12960 screenA156000Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12992_13024 : List CellEndpoint := [
  ⟨3242980,3551599⟩,
  ⟨3242934,3551558⟩,
  ⟨3242888,3551518⟩,
  ⟨3242842,3551477⟩,
  ⟨3242796,3551437⟩,
  ⟨3242750,3551396⟩,
  ⟨3242705,3551356⟩,
  ⟨3242659,3551315⟩,
  ⟨3242613,3551275⟩,
  ⟨3242567,3551234⟩,
  ⟨3242521,3551194⟩,
  ⟨3242475,3551153⟩,
  ⟨3242429,3551113⟩,
  ⟨3242384,3551072⟩,
  ⟨3242338,3551032⟩,
  ⟨3242292,3550991⟩,
  ⟨3242246,3550951⟩,
  ⟨3242200,3550910⟩,
  ⟨3242154,3550870⟩,
  ⟨3242109,3550829⟩,
  ⟨3242063,3550789⟩,
  ⟨3242017,3550749⟩,
  ⟨3241971,3550708⟩,
  ⟨3241925,3550668⟩,
  ⟨3241880,3550627⟩,
  ⟨3241834,3550587⟩,
  ⟨3241788,3550546⟩,
  ⟨3241742,3550506⟩,
  ⟨3241696,3550465⟩,
  ⟨3241651,3550425⟩,
  ⟨3241605,3550385⟩,
  ⟨3241559,3550344⟩
]

theorem screenA156000Block12992_13024 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12992 screenA156000Boundary13024 screenA156000Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 12992 screenA156000Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13024_13056 : List CellEndpoint := [
  ⟨3241513,3550304⟩,
  ⟨3241467,3550263⟩,
  ⟨3241422,3550223⟩,
  ⟨3241376,3550182⟩,
  ⟨3241330,3550142⟩,
  ⟨3241284,3550102⟩,
  ⟨3241239,3550061⟩,
  ⟨3241193,3550021⟩,
  ⟨3241147,3549980⟩,
  ⟨3241101,3549940⟩,
  ⟨3241056,3549900⟩,
  ⟨3241010,3549859⟩,
  ⟨3240964,3549819⟩,
  ⟨3240918,3549778⟩,
  ⟨3240872,3549738⟩,
  ⟨3240827,3549698⟩,
  ⟨3240781,3549657⟩,
  ⟨3240735,3549617⟩,
  ⟨3240689,3549577⟩,
  ⟨3240644,3549536⟩,
  ⟨3240598,3549496⟩,
  ⟨3240552,3549455⟩,
  ⟨3240506,3549415⟩,
  ⟨3240461,3549375⟩,
  ⟨3240415,3549334⟩,
  ⟨3240369,3549294⟩,
  ⟨3240324,3549254⟩,
  ⟨3240278,3549213⟩,
  ⟨3240232,3549173⟩,
  ⟨3240186,3549133⟩,
  ⟨3240141,3549092⟩,
  ⟨3240095,3549052⟩
]

theorem screenA156000Block13024_13056 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13024 screenA156000Boundary13056 screenA156000Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13024 screenA156000Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13056_13088 : List CellEndpoint := [
  ⟨3240049,3549012⟩,
  ⟨3240004,3548971⟩,
  ⟨3239958,3548931⟩,
  ⟨3239912,3548891⟩,
  ⟨3239866,3548850⟩,
  ⟨3239821,3548810⟩,
  ⟨3239775,3548770⟩,
  ⟨3239729,3548729⟩,
  ⟨3239684,3548689⟩,
  ⟨3239638,3548649⟩,
  ⟨3239592,3548608⟩,
  ⟨3239547,3548568⟩,
  ⟨3239501,3548528⟩,
  ⟨3239455,3548487⟩,
  ⟨3239410,3548447⟩,
  ⟨3239364,3548407⟩,
  ⟨3239318,3548366⟩,
  ⟨3239273,3548326⟩,
  ⟨3239227,3548286⟩,
  ⟨3239181,3548246⟩,
  ⟨3239136,3548205⟩,
  ⟨3239090,3548165⟩,
  ⟨3239044,3548125⟩,
  ⟨3238999,3548084⟩,
  ⟨3238953,3548044⟩,
  ⟨3238907,3548004⟩,
  ⟨3238862,3547964⟩,
  ⟨3238816,3547923⟩,
  ⟨3238771,3547883⟩,
  ⟨3238725,3547843⟩,
  ⟨3238679,3547803⟩,
  ⟨3238634,3547762⟩
]

theorem screenA156000Block13056_13088 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13056 screenA156000Boundary13088 screenA156000Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13056 screenA156000Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13088_13120 : List CellEndpoint := [
  ⟨3238588,3547722⟩,
  ⟨3238542,3547682⟩,
  ⟨3238497,3547642⟩,
  ⟨3238451,3547601⟩,
  ⟨3238406,3547561⟩,
  ⟨3238360,3547521⟩,
  ⟨3238314,3547481⟩,
  ⟨3238269,3547440⟩,
  ⟨3238223,3547400⟩,
  ⟨3238178,3547360⟩,
  ⟨3238132,3547320⟩,
  ⟨3238086,3547280⟩,
  ⟨3238041,3547239⟩,
  ⟨3237995,3547199⟩,
  ⟨3237950,3547159⟩,
  ⟨3237904,3547119⟩,
  ⟨3237858,3547078⟩,
  ⟨3237813,3547038⟩,
  ⟨3237767,3546998⟩,
  ⟨3237722,3546958⟩,
  ⟨3237676,3546918⟩,
  ⟨3237631,3546877⟩,
  ⟨3237585,3546837⟩,
  ⟨3237539,3546797⟩,
  ⟨3237494,3546757⟩,
  ⟨3237448,3546717⟩,
  ⟨3237403,3546676⟩,
  ⟨3237357,3546636⟩,
  ⟨3237312,3546596⟩,
  ⟨3237266,3546556⟩,
  ⟨3237221,3546516⟩,
  ⟨3237175,3546476⟩
]

theorem screenA156000Block13088_13120 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13088 screenA156000Boundary13120 screenA156000Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13088 screenA156000Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13120_13152 : List CellEndpoint := [
  ⟨3237130,3546435⟩,
  ⟨3237084,3546395⟩,
  ⟨3237038,3546355⟩,
  ⟨3236993,3546315⟩,
  ⟨3236947,3546275⟩,
  ⟨3236902,3546235⟩,
  ⟨3236856,3546194⟩,
  ⟨3236811,3546154⟩,
  ⟨3236765,3546114⟩,
  ⟨3236720,3546074⟩,
  ⟨3236674,3546034⟩,
  ⟨3236629,3545994⟩,
  ⟨3236583,3545954⟩,
  ⟨3236538,3545913⟩,
  ⟨3236492,3545873⟩,
  ⟨3236447,3545833⟩,
  ⟨3236401,3545793⟩,
  ⟨3236356,3545753⟩,
  ⟨3236310,3545713⟩,
  ⟨3236265,3545673⟩,
  ⟨3236219,3545633⟩,
  ⟨3236174,3545593⟩,
  ⟨3236128,3545552⟩,
  ⟨3236083,3545512⟩,
  ⟨3236037,3545472⟩,
  ⟨3235992,3545432⟩,
  ⟨3235947,3545392⟩,
  ⟨3235901,3545352⟩,
  ⟨3235856,3545312⟩,
  ⟨3235810,3545272⟩,
  ⟨3235765,3545232⟩,
  ⟨3235719,3545192⟩
]

theorem screenA156000Block13120_13152 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13120 screenA156000Boundary13152 screenA156000Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13120 screenA156000Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13152_13184 : List CellEndpoint := [
  ⟨3235674,3545151⟩,
  ⟨3235628,3545111⟩,
  ⟨3235583,3545071⟩,
  ⟨3235537,3545031⟩,
  ⟨3235492,3544991⟩,
  ⟨3235447,3544951⟩,
  ⟨3235401,3544911⟩,
  ⟨3235356,3544871⟩,
  ⟨3235310,3544831⟩,
  ⟨3235265,3544791⟩,
  ⟨3235219,3544751⟩,
  ⟨3235174,3544711⟩,
  ⟨3235129,3544671⟩,
  ⟨3235083,3544631⟩,
  ⟨3235038,3544591⟩,
  ⟨3234992,3544551⟩,
  ⟨3234947,3544511⟩,
  ⟨3234901,3544470⟩,
  ⟨3234856,3544430⟩,
  ⟨3234811,3544390⟩,
  ⟨3234765,3544350⟩,
  ⟨3234720,3544310⟩,
  ⟨3234674,3544270⟩,
  ⟨3234629,3544230⟩,
  ⟨3234584,3544190⟩,
  ⟨3234538,3544150⟩,
  ⟨3234493,3544110⟩,
  ⟨3234447,3544070⟩,
  ⟨3234402,3544030⟩,
  ⟨3234357,3543990⟩,
  ⟨3234311,3543950⟩,
  ⟨3234266,3543910⟩
]

theorem screenA156000Block13152_13184 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13152 screenA156000Boundary13184 screenA156000Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13152 screenA156000Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13184_13216 : List CellEndpoint := [
  ⟨3234221,3543870⟩,
  ⟨3234175,3543830⟩,
  ⟨3234130,3543790⟩,
  ⟨3234084,3543750⟩,
  ⟨3234039,3543710⟩,
  ⟨3233994,3543670⟩,
  ⟨3233948,3543630⟩,
  ⟨3233903,3543590⟩,
  ⟨3233858,3543550⟩,
  ⟨3233812,3543510⟩,
  ⟨3233767,3543470⟩,
  ⟨3233722,3543430⟩,
  ⟨3233676,3543390⟩,
  ⟨3233631,3543350⟩,
  ⟨3233586,3543311⟩,
  ⟨3233540,3543271⟩,
  ⟨3233495,3543231⟩,
  ⟨3233449,3543191⟩,
  ⟨3233404,3543151⟩,
  ⟨3233359,3543111⟩,
  ⟨3233314,3543071⟩,
  ⟨3233268,3543031⟩,
  ⟨3233223,3542991⟩,
  ⟨3233178,3542951⟩,
  ⟨3233132,3542911⟩,
  ⟨3233087,3542871⟩,
  ⟨3233042,3542831⟩,
  ⟨3232996,3542791⟩,
  ⟨3232951,3542751⟩,
  ⟨3232906,3542711⟩,
  ⟨3232860,3542672⟩,
  ⟨3232815,3542632⟩
]

theorem screenA156000Block13184_13216 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13184 screenA156000Boundary13216 screenA156000Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13184 screenA156000Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13216_13248 : List CellEndpoint := [
  ⟨3232770,3542592⟩,
  ⟨3232724,3542552⟩,
  ⟨3232679,3542512⟩,
  ⟨3232634,3542472⟩,
  ⟨3232589,3542432⟩,
  ⟨3232543,3542392⟩,
  ⟨3232498,3542352⟩,
  ⟨3232453,3542312⟩,
  ⟨3232408,3542272⟩,
  ⟨3232362,3542233⟩,
  ⟨3232317,3542193⟩,
  ⟨3232272,3542153⟩,
  ⟨3232226,3542113⟩,
  ⟨3232181,3542073⟩,
  ⟨3232136,3542033⟩,
  ⟨3232091,3541993⟩,
  ⟨3232045,3541953⟩,
  ⟨3232000,3541914⟩,
  ⟨3231955,3541874⟩,
  ⟨3231910,3541834⟩,
  ⟨3231864,3541794⟩,
  ⟨3231819,3541754⟩,
  ⟨3231774,3541714⟩,
  ⟨3231729,3541674⟩,
  ⟨3231683,3541635⟩,
  ⟨3231638,3541595⟩,
  ⟨3231593,3541555⟩,
  ⟨3231548,3541515⟩,
  ⟨3231503,3541475⟩,
  ⟨3231457,3541435⟩,
  ⟨3231412,3541395⟩,
  ⟨3231367,3541356⟩
]

theorem screenA156000Block13216_13248 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13216 screenA156000Boundary13248 screenA156000Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13216 screenA156000Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13248_13280 : List CellEndpoint := [
  ⟨3231322,3541316⟩,
  ⟨3231277,3541276⟩,
  ⟨3231231,3541236⟩,
  ⟨3231186,3541196⟩,
  ⟨3231141,3541157⟩,
  ⟨3231096,3541117⟩,
  ⟨3231051,3541077⟩,
  ⟨3231005,3541037⟩,
  ⟨3230960,3540997⟩,
  ⟨3230915,3540957⟩,
  ⟨3230870,3540918⟩,
  ⟨3230825,3540878⟩,
  ⟨3230779,3540838⟩,
  ⟨3230734,3540798⟩,
  ⟨3230689,3540758⟩,
  ⟨3230644,3540719⟩,
  ⟨3230599,3540679⟩,
  ⟨3230554,3540639⟩,
  ⟨3230508,3540599⟩,
  ⟨3230463,3540560⟩,
  ⟨3230418,3540520⟩,
  ⟨3230373,3540480⟩,
  ⟨3230328,3540440⟩,
  ⟨3230283,3540400⟩,
  ⟨3230237,3540361⟩,
  ⟨3230192,3540321⟩,
  ⟨3230147,3540281⟩,
  ⟨3230102,3540241⟩,
  ⟨3230057,3540202⟩,
  ⟨3230012,3540162⟩,
  ⟨3229967,3540122⟩,
  ⟨3229921,3540082⟩
]

theorem screenA156000Block13248_13280 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13248 screenA156000Boundary13280 screenA156000Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13248 screenA156000Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13280_13312 : List CellEndpoint := [
  ⟨3229876,3540043⟩,
  ⟨3229831,3540003⟩,
  ⟨3229786,3539963⟩,
  ⟨3229741,3539923⟩,
  ⟨3229696,3539884⟩,
  ⟨3229651,3539844⟩,
  ⟨3229606,3539804⟩,
  ⟨3229561,3539764⟩,
  ⟨3229515,3539725⟩,
  ⟨3229470,3539685⟩,
  ⟨3229425,3539645⟩,
  ⟨3229380,3539606⟩,
  ⟨3229335,3539566⟩,
  ⟨3229290,3539526⟩,
  ⟨3229245,3539486⟩,
  ⟨3229200,3539447⟩,
  ⟨3229155,3539407⟩,
  ⟨3229110,3539367⟩,
  ⟨3229064,3539328⟩,
  ⟨3229019,3539288⟩,
  ⟨3228974,3539248⟩,
  ⟨3228929,3539209⟩,
  ⟨3228884,3539169⟩,
  ⟨3228839,3539129⟩,
  ⟨3228794,3539089⟩,
  ⟨3228749,3539050⟩,
  ⟨3228704,3539010⟩,
  ⟨3228659,3538970⟩,
  ⟨3228614,3538931⟩,
  ⟨3228569,3538891⟩,
  ⟨3228524,3538851⟩,
  ⟨3228479,3538812⟩
]

theorem screenA156000Block13280_13312 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13280 screenA156000Boundary13312 screenA156000Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13280 screenA156000Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows12800_12864 : List CellEndpoint := screenA156000Rows12800_12832++screenA156000Rows12832_12864
theorem screenA156000Block12800_12864 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12800 screenA156000Boundary12864 screenA156000Rows12800_12864 :=
  screenA156000Block12800_12832.append screenA156000Block12832_12864

def screenA156000Rows12864_12928 : List CellEndpoint := screenA156000Rows12864_12896++screenA156000Rows12896_12928
theorem screenA156000Block12864_12928 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12864 screenA156000Boundary12928 screenA156000Rows12864_12928 :=
  screenA156000Block12864_12896.append screenA156000Block12896_12928

def screenA156000Rows12800_12928 : List CellEndpoint := screenA156000Rows12800_12864++screenA156000Rows12864_12928
theorem screenA156000Block12800_12928 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12800 screenA156000Boundary12928 screenA156000Rows12800_12928 :=
  screenA156000Block12800_12864.append screenA156000Block12864_12928

def screenA156000Rows12928_12992 : List CellEndpoint := screenA156000Rows12928_12960++screenA156000Rows12960_12992
theorem screenA156000Block12928_12992 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12928 screenA156000Boundary12992 screenA156000Rows12928_12992 :=
  screenA156000Block12928_12960.append screenA156000Block12960_12992

def screenA156000Rows12992_13056 : List CellEndpoint := screenA156000Rows12992_13024++screenA156000Rows13024_13056
theorem screenA156000Block12992_13056 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12992 screenA156000Boundary13056 screenA156000Rows12992_13056 :=
  screenA156000Block12992_13024.append screenA156000Block13024_13056

def screenA156000Rows12928_13056 : List CellEndpoint := screenA156000Rows12928_12992++screenA156000Rows12992_13056
theorem screenA156000Block12928_13056 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12928 screenA156000Boundary13056 screenA156000Rows12928_13056 :=
  screenA156000Block12928_12992.append screenA156000Block12992_13056

def screenA156000Rows12800_13056 : List CellEndpoint := screenA156000Rows12800_12928++screenA156000Rows12928_13056
theorem screenA156000Block12800_13056 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12800 screenA156000Boundary13056 screenA156000Rows12800_13056 :=
  screenA156000Block12800_12928.append screenA156000Block12928_13056

def screenA156000Rows13056_13120 : List CellEndpoint := screenA156000Rows13056_13088++screenA156000Rows13088_13120
theorem screenA156000Block13056_13120 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13056 screenA156000Boundary13120 screenA156000Rows13056_13120 :=
  screenA156000Block13056_13088.append screenA156000Block13088_13120

def screenA156000Rows13120_13184 : List CellEndpoint := screenA156000Rows13120_13152++screenA156000Rows13152_13184
theorem screenA156000Block13120_13184 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13120 screenA156000Boundary13184 screenA156000Rows13120_13184 :=
  screenA156000Block13120_13152.append screenA156000Block13152_13184

def screenA156000Rows13056_13184 : List CellEndpoint := screenA156000Rows13056_13120++screenA156000Rows13120_13184
theorem screenA156000Block13056_13184 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13056 screenA156000Boundary13184 screenA156000Rows13056_13184 :=
  screenA156000Block13056_13120.append screenA156000Block13120_13184

def screenA156000Rows13184_13248 : List CellEndpoint := screenA156000Rows13184_13216++screenA156000Rows13216_13248
theorem screenA156000Block13184_13248 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13184 screenA156000Boundary13248 screenA156000Rows13184_13248 :=
  screenA156000Block13184_13216.append screenA156000Block13216_13248

def screenA156000Rows13248_13312 : List CellEndpoint := screenA156000Rows13248_13280++screenA156000Rows13280_13312
theorem screenA156000Block13248_13312 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13248 screenA156000Boundary13312 screenA156000Rows13248_13312 :=
  screenA156000Block13248_13280.append screenA156000Block13280_13312

def screenA156000Rows13184_13312 : List CellEndpoint := screenA156000Rows13184_13248++screenA156000Rows13248_13312
theorem screenA156000Block13184_13312 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13184 screenA156000Boundary13312 screenA156000Rows13184_13312 :=
  screenA156000Block13184_13248.append screenA156000Block13248_13312

def screenA156000Rows13056_13312 : List CellEndpoint := screenA156000Rows13056_13184++screenA156000Rows13184_13312
theorem screenA156000Block13056_13312 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13056 screenA156000Boundary13312 screenA156000Rows13056_13312 :=
  screenA156000Block13056_13184.append screenA156000Block13184_13312

def screenA156000Rows12800_13312 : List CellEndpoint := screenA156000Rows12800_13056++screenA156000Rows13056_13312
theorem screenA156000Block12800_13312 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12800 screenA156000Boundary13312 screenA156000Rows12800_13312 :=
  screenA156000Block12800_13056.append screenA156000Block13056_13312

end V8.RealModel.ScreenGrid
