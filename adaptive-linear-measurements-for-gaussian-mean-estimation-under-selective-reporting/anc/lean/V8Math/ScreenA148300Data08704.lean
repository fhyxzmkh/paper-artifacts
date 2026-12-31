import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows08704_08736 : List CellEndpoint := [
  ⟨3456652,3744181⟩,
  ⟨3456589,3744124⟩,
  ⟨3456526,3744066⟩,
  ⟨3456463,3744008⟩,
  ⟨3456400,3743950⟩,
  ⟨3456337,3743893⟩,
  ⟨3456275,3743835⟩,
  ⟨3456212,3743777⟩,
  ⟨3456149,3743720⟩,
  ⟨3456086,3743662⟩,
  ⟨3456023,3743605⟩,
  ⟨3455960,3743547⟩,
  ⟨3455898,3743489⟩,
  ⟨3455835,3743432⟩,
  ⟨3455772,3743374⟩,
  ⟨3455709,3743316⟩,
  ⟨3455646,3743259⟩,
  ⟨3455584,3743201⟩,
  ⟨3455521,3743144⟩,
  ⟨3455458,3743086⟩,
  ⟨3455395,3743028⟩,
  ⟨3455332,3742971⟩,
  ⟨3455270,3742913⟩,
  ⟨3455207,3742856⟩,
  ⟨3455144,3742798⟩,
  ⟨3455081,3742741⟩,
  ⟨3455019,3742683⟩,
  ⟨3454956,3742625⟩,
  ⟨3454893,3742568⟩,
  ⟨3454830,3742510⟩,
  ⟨3454768,3742453⟩,
  ⟨3454705,3742395⟩
]

theorem screenA148300Block08704_08736 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08704 screenA148300Boundary08736 screenA148300Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8704 screenA148300Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08736_08768 : List CellEndpoint := [
  ⟨3454642,3742338⟩,
  ⟨3454579,3742280⟩,
  ⟨3454517,3742223⟩,
  ⟨3454454,3742165⟩,
  ⟨3454391,3742108⟩,
  ⟨3454329,3742050⟩,
  ⟨3454266,3741993⟩,
  ⟨3454203,3741935⟩,
  ⟨3454141,3741878⟩,
  ⟨3454078,3741820⟩,
  ⟨3454015,3741763⟩,
  ⟨3453953,3741706⟩,
  ⟨3453890,3741648⟩,
  ⟨3453827,3741591⟩,
  ⟨3453765,3741533⟩,
  ⟨3453702,3741476⟩,
  ⟨3453639,3741418⟩,
  ⟨3453577,3741361⟩,
  ⟨3453514,3741304⟩,
  ⟨3453452,3741246⟩,
  ⟨3453389,3741189⟩,
  ⟨3453326,3741131⟩,
  ⟨3453264,3741074⟩,
  ⟨3453201,3741017⟩,
  ⟨3453139,3740959⟩,
  ⟨3453076,3740902⟩,
  ⟨3453013,3740844⟩,
  ⟨3452951,3740787⟩,
  ⟨3452888,3740730⟩,
  ⟨3452826,3740672⟩,
  ⟨3452763,3740615⟩,
  ⟨3452701,3740558⟩
]

theorem screenA148300Block08736_08768 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08736 screenA148300Boundary08768 screenA148300Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8736 screenA148300Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08768_08800 : List CellEndpoint := [
  ⟨3452638,3740500⟩,
  ⟨3452576,3740443⟩,
  ⟨3452513,3740386⟩,
  ⟨3452451,3740328⟩,
  ⟨3452388,3740271⟩,
  ⟨3452326,3740214⟩,
  ⟨3452263,3740156⟩,
  ⟨3452201,3740099⟩,
  ⟨3452138,3740042⟩,
  ⟨3452076,3739985⟩,
  ⟨3452013,3739927⟩,
  ⟨3451951,3739870⟩,
  ⟨3451888,3739813⟩,
  ⟨3451826,3739756⟩,
  ⟨3451763,3739698⟩,
  ⟨3451701,3739641⟩,
  ⟨3451638,3739584⟩,
  ⟨3451576,3739527⟩,
  ⟨3451514,3739469⟩,
  ⟨3451451,3739412⟩,
  ⟨3451389,3739355⟩,
  ⟨3451326,3739298⟩,
  ⟨3451264,3739241⟩,
  ⟨3451201,3739183⟩,
  ⟨3451139,3739126⟩,
  ⟨3451077,3739069⟩,
  ⟨3451014,3739012⟩,
  ⟨3450952,3738955⟩,
  ⟨3450890,3738897⟩,
  ⟨3450827,3738840⟩,
  ⟨3450765,3738783⟩,
  ⟨3450703,3738726⟩
]

theorem screenA148300Block08768_08800 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08768 screenA148300Boundary08800 screenA148300Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8768 screenA148300Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08800_08832 : List CellEndpoint := [
  ⟨3450640,3738669⟩,
  ⟨3450578,3738612⟩,
  ⟨3450515,3738554⟩,
  ⟨3450453,3738497⟩,
  ⟨3450391,3738440⟩,
  ⟨3450329,3738383⟩,
  ⟨3450266,3738326⟩,
  ⟨3450204,3738269⟩,
  ⟨3450142,3738212⟩,
  ⟨3450079,3738155⟩,
  ⟨3450017,3738098⟩,
  ⟨3449955,3738041⟩,
  ⟨3449892,3737983⟩,
  ⟨3449830,3737926⟩,
  ⟨3449768,3737869⟩,
  ⟨3449706,3737812⟩,
  ⟨3449643,3737755⟩,
  ⟨3449581,3737698⟩,
  ⟨3449519,3737641⟩,
  ⟨3449457,3737584⟩,
  ⟨3449395,3737527⟩,
  ⟨3449332,3737470⟩,
  ⟨3449270,3737413⟩,
  ⟨3449208,3737356⟩,
  ⟨3449146,3737299⟩,
  ⟨3449083,3737242⟩,
  ⟨3449021,3737185⟩,
  ⟨3448959,3737128⟩,
  ⟨3448897,3737071⟩,
  ⟨3448835,3737014⟩,
  ⟨3448772,3736957⟩,
  ⟨3448710,3736900⟩
]

theorem screenA148300Block08800_08832 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08800 screenA148300Boundary08832 screenA148300Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8800 screenA148300Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08832_08864 : List CellEndpoint := [
  ⟨3448648,3736843⟩,
  ⟨3448586,3736786⟩,
  ⟨3448524,3736729⟩,
  ⟨3448462,3736672⟩,
  ⟨3448400,3736615⟩,
  ⟨3448337,3736558⟩,
  ⟨3448275,3736501⟩,
  ⟨3448213,3736444⟩,
  ⟨3448151,3736388⟩,
  ⟨3448089,3736331⟩,
  ⟨3448027,3736274⟩,
  ⟨3447965,3736217⟩,
  ⟨3447903,3736160⟩,
  ⟨3447840,3736103⟩,
  ⟨3447778,3736046⟩,
  ⟨3447716,3735989⟩,
  ⟨3447654,3735932⟩,
  ⟨3447592,3735875⟩,
  ⟨3447530,3735819⟩,
  ⟨3447468,3735762⟩,
  ⟨3447406,3735705⟩,
  ⟨3447344,3735648⟩,
  ⟨3447282,3735591⟩,
  ⟨3447220,3735534⟩,
  ⟨3447158,3735478⟩,
  ⟨3447096,3735421⟩,
  ⟨3447034,3735364⟩,
  ⟨3446972,3735307⟩,
  ⟨3446910,3735250⟩,
  ⟨3446848,3735193⟩,
  ⟨3446786,3735137⟩,
  ⟨3446724,3735080⟩
]

theorem screenA148300Block08832_08864 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08832 screenA148300Boundary08864 screenA148300Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8832 screenA148300Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08864_08896 : List CellEndpoint := [
  ⟨3446662,3735023⟩,
  ⟨3446600,3734966⟩,
  ⟨3446538,3734910⟩,
  ⟨3446476,3734853⟩,
  ⟨3446414,3734796⟩,
  ⟨3446352,3734739⟩,
  ⟨3446290,3734683⟩,
  ⟨3446228,3734626⟩,
  ⟨3446166,3734569⟩,
  ⟨3446104,3734512⟩,
  ⟨3446042,3734456⟩,
  ⟨3445980,3734399⟩,
  ⟨3445918,3734342⟩,
  ⟨3445856,3734285⟩,
  ⟨3445794,3734229⟩,
  ⟨3445732,3734172⟩,
  ⟨3445671,3734115⟩,
  ⟨3445609,3734059⟩,
  ⟨3445547,3734002⟩,
  ⟨3445485,3733945⟩,
  ⟨3445423,3733889⟩,
  ⟨3445361,3733832⟩,
  ⟨3445299,3733775⟩,
  ⟨3445237,3733719⟩,
  ⟨3445176,3733662⟩,
  ⟨3445114,3733605⟩,
  ⟨3445052,3733549⟩,
  ⟨3444990,3733492⟩,
  ⟨3444928,3733435⟩,
  ⟨3444866,3733379⟩,
  ⟨3444805,3733322⟩,
  ⟨3444743,3733266⟩
]

theorem screenA148300Block08864_08896 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08864 screenA148300Boundary08896 screenA148300Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8864 screenA148300Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08896_08928 : List CellEndpoint := [
  ⟨3444681,3733209⟩,
  ⟨3444619,3733152⟩,
  ⟨3444557,3733096⟩,
  ⟨3444496,3733039⟩,
  ⟨3444434,3732983⟩,
  ⟨3444372,3732926⟩,
  ⟨3444310,3732869⟩,
  ⟨3444248,3732813⟩,
  ⟨3444187,3732756⟩,
  ⟨3444125,3732700⟩,
  ⟨3444063,3732643⟩,
  ⟨3444001,3732587⟩,
  ⟨3443940,3732530⟩,
  ⟨3443878,3732474⟩,
  ⟨3443816,3732417⟩,
  ⟨3443755,3732361⟩,
  ⟨3443693,3732304⟩,
  ⟨3443631,3732248⟩,
  ⟨3443569,3732191⟩,
  ⟨3443508,3732135⟩,
  ⟨3443446,3732078⟩,
  ⟨3443384,3732022⟩,
  ⟨3443323,3731965⟩,
  ⟨3443261,3731909⟩,
  ⟨3443199,3731852⟩,
  ⟨3443138,3731796⟩,
  ⟨3443076,3731739⟩,
  ⟨3443014,3731683⟩,
  ⟨3442953,3731626⟩,
  ⟨3442891,3731570⟩,
  ⟨3442829,3731513⟩,
  ⟨3442768,3731457⟩
]

theorem screenA148300Block08896_08928 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08896 screenA148300Boundary08928 screenA148300Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8896 screenA148300Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08928_08960 : List CellEndpoint := [
  ⟨3442706,3731401⟩,
  ⟨3442644,3731344⟩,
  ⟨3442583,3731288⟩,
  ⟨3442521,3731231⟩,
  ⟨3442460,3731175⟩,
  ⟨3442398,3731119⟩,
  ⟨3442336,3731062⟩,
  ⟨3442275,3731006⟩,
  ⟨3442213,3730949⟩,
  ⟨3442152,3730893⟩,
  ⟨3442090,3730837⟩,
  ⟨3442028,3730780⟩,
  ⟨3441967,3730724⟩,
  ⟨3441905,3730668⟩,
  ⟨3441844,3730611⟩,
  ⟨3441782,3730555⟩,
  ⟨3441721,3730499⟩,
  ⟨3441659,3730442⟩,
  ⟨3441598,3730386⟩,
  ⟨3441536,3730330⟩,
  ⟨3441475,3730273⟩,
  ⟨3441413,3730217⟩,
  ⟨3441352,3730161⟩,
  ⟨3441290,3730104⟩,
  ⟨3441229,3730048⟩,
  ⟨3441167,3729992⟩,
  ⟨3441106,3729935⟩,
  ⟨3441044,3729879⟩,
  ⟨3440983,3729823⟩,
  ⟨3440921,3729767⟩,
  ⟨3440860,3729710⟩,
  ⟨3440798,3729654⟩
]

theorem screenA148300Block08928_08960 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08928 screenA148300Boundary08960 screenA148300Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8928 screenA148300Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08960_08992 : List CellEndpoint := [
  ⟨3440737,3729598⟩,
  ⟨3440675,3729542⟩,
  ⟨3440614,3729485⟩,
  ⟨3440552,3729429⟩,
  ⟨3440491,3729373⟩,
  ⟨3440430,3729317⟩,
  ⟨3440368,3729260⟩,
  ⟨3440307,3729204⟩,
  ⟨3440245,3729148⟩,
  ⟨3440184,3729092⟩,
  ⟨3440123,3729036⟩,
  ⟨3440061,3728979⟩,
  ⟨3440000,3728923⟩,
  ⟨3439938,3728867⟩,
  ⟨3439877,3728811⟩,
  ⟨3439816,3728755⟩,
  ⟨3439754,3728699⟩,
  ⟨3439693,3728642⟩,
  ⟨3439632,3728586⟩,
  ⟨3439570,3728530⟩,
  ⟨3439509,3728474⟩,
  ⟨3439448,3728418⟩,
  ⟨3439386,3728362⟩,
  ⟨3439325,3728306⟩,
  ⟨3439264,3728250⟩,
  ⟨3439202,3728193⟩,
  ⟨3439141,3728137⟩,
  ⟨3439080,3728081⟩,
  ⟨3439018,3728025⟩,
  ⟨3438957,3727969⟩,
  ⟨3438896,3727913⟩,
  ⟨3438834,3727857⟩
]

theorem screenA148300Block08960_08992 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08960 screenA148300Boundary08992 screenA148300Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8960 screenA148300Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08992_09024 : List CellEndpoint := [
  ⟨3438773,3727801⟩,
  ⟨3438712,3727745⟩,
  ⟨3438651,3727689⟩,
  ⟨3438589,3727633⟩,
  ⟨3438528,3727577⟩,
  ⟨3438467,3727521⟩,
  ⟨3438406,3727464⟩,
  ⟨3438344,3727408⟩,
  ⟨3438283,3727352⟩,
  ⟨3438222,3727296⟩,
  ⟨3438161,3727240⟩,
  ⟨3438099,3727184⟩,
  ⟨3438038,3727128⟩,
  ⟨3437977,3727072⟩,
  ⟨3437916,3727016⟩,
  ⟨3437855,3726960⟩,
  ⟨3437793,3726904⟩,
  ⟨3437732,3726848⟩,
  ⟨3437671,3726792⟩,
  ⟨3437610,3726736⟩,
  ⟨3437549,3726680⟩,
  ⟨3437488,3726625⟩,
  ⟨3437426,3726569⟩,
  ⟨3437365,3726513⟩,
  ⟨3437304,3726457⟩,
  ⟨3437243,3726401⟩,
  ⟨3437182,3726345⟩,
  ⟨3437121,3726289⟩,
  ⟨3437059,3726233⟩,
  ⟨3436998,3726177⟩,
  ⟨3436937,3726121⟩,
  ⟨3436876,3726065⟩
]

theorem screenA148300Block08992_09024 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08992 screenA148300Boundary09024 screenA148300Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 8992 screenA148300Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09024_09056 : List CellEndpoint := [
  ⟨3436815,3726009⟩,
  ⟨3436754,3725953⟩,
  ⟨3436693,3725898⟩,
  ⟨3436632,3725842⟩,
  ⟨3436571,3725786⟩,
  ⟨3436510,3725730⟩,
  ⟨3436448,3725674⟩,
  ⟨3436387,3725618⟩,
  ⟨3436326,3725562⟩,
  ⟨3436265,3725507⟩,
  ⟨3436204,3725451⟩,
  ⟨3436143,3725395⟩,
  ⟨3436082,3725339⟩,
  ⟨3436021,3725283⟩,
  ⟨3435960,3725227⟩,
  ⟨3435899,3725172⟩,
  ⟨3435838,3725116⟩,
  ⟨3435777,3725060⟩,
  ⟨3435716,3725004⟩,
  ⟨3435655,3724948⟩,
  ⟨3435594,3724893⟩,
  ⟨3435533,3724837⟩,
  ⟨3435472,3724781⟩,
  ⟨3435411,3724725⟩,
  ⟨3435350,3724669⟩,
  ⟨3435289,3724614⟩,
  ⟨3435228,3724558⟩,
  ⟨3435167,3724502⟩,
  ⟨3435106,3724446⟩,
  ⟨3435045,3724391⟩,
  ⟨3434984,3724335⟩,
  ⟨3434923,3724279⟩
]

theorem screenA148300Block09024_09056 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09024 screenA148300Boundary09056 screenA148300Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9024 screenA148300Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09056_09088 : List CellEndpoint := [
  ⟨3434862,3724223⟩,
  ⟨3434801,3724168⟩,
  ⟨3434741,3724112⟩,
  ⟨3434680,3724056⟩,
  ⟨3434619,3724001⟩,
  ⟨3434558,3723945⟩,
  ⟨3434497,3723889⟩,
  ⟨3434436,3723834⟩,
  ⟨3434375,3723778⟩,
  ⟨3434314,3723722⟩,
  ⟨3434253,3723667⟩,
  ⟨3434192,3723611⟩,
  ⟨3434132,3723555⟩,
  ⟨3434071,3723500⟩,
  ⟨3434010,3723444⟩,
  ⟨3433949,3723388⟩,
  ⟨3433888,3723333⟩,
  ⟨3433827,3723277⟩,
  ⟨3433766,3723221⟩,
  ⟨3433706,3723166⟩,
  ⟨3433645,3723110⟩,
  ⟨3433584,3723055⟩,
  ⟨3433523,3722999⟩,
  ⟨3433462,3722943⟩,
  ⟨3433402,3722888⟩,
  ⟨3433341,3722832⟩,
  ⟨3433280,3722777⟩,
  ⟨3433219,3722721⟩,
  ⟨3433158,3722665⟩,
  ⟨3433098,3722610⟩,
  ⟨3433037,3722554⟩,
  ⟨3432976,3722499⟩
]

theorem screenA148300Block09056_09088 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09056 screenA148300Boundary09088 screenA148300Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9056 screenA148300Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09088_09120 : List CellEndpoint := [
  ⟨3432915,3722443⟩,
  ⟨3432855,3722388⟩,
  ⟨3432794,3722332⟩,
  ⟨3432733,3722277⟩,
  ⟨3432672,3722221⟩,
  ⟨3432612,3722165⟩,
  ⟨3432551,3722110⟩,
  ⟨3432490,3722054⟩,
  ⟨3432430,3721999⟩,
  ⟨3432369,3721943⟩,
  ⟨3432308,3721888⟩,
  ⟨3432247,3721832⟩,
  ⟨3432187,3721777⟩,
  ⟨3432126,3721721⟩,
  ⟨3432065,3721666⟩,
  ⟨3432005,3721611⟩,
  ⟨3431944,3721555⟩,
  ⟨3431883,3721500⟩,
  ⟨3431823,3721444⟩,
  ⟨3431762,3721389⟩,
  ⟨3431701,3721333⟩,
  ⟨3431641,3721278⟩,
  ⟨3431580,3721222⟩,
  ⟨3431519,3721167⟩,
  ⟨3431459,3721112⟩,
  ⟨3431398,3721056⟩,
  ⟨3431338,3721001⟩,
  ⟨3431277,3720945⟩,
  ⟨3431216,3720890⟩,
  ⟨3431156,3720834⟩,
  ⟨3431095,3720779⟩,
  ⟨3431034,3720724⟩
]

theorem screenA148300Block09088_09120 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09088 screenA148300Boundary09120 screenA148300Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9088 screenA148300Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09120_09152 : List CellEndpoint := [
  ⟨3430974,3720668⟩,
  ⟨3430913,3720613⟩,
  ⟨3430853,3720558⟩,
  ⟨3430792,3720502⟩,
  ⟨3430732,3720447⟩,
  ⟨3430671,3720391⟩,
  ⟨3430610,3720336⟩,
  ⟨3430550,3720281⟩,
  ⟨3430489,3720225⟩,
  ⟨3430429,3720170⟩,
  ⟨3430368,3720115⟩,
  ⟨3430308,3720059⟩,
  ⟨3430247,3720004⟩,
  ⟨3430187,3719949⟩,
  ⟨3430126,3719894⟩,
  ⟨3430066,3719838⟩,
  ⟨3430005,3719783⟩,
  ⟨3429945,3719728⟩,
  ⟨3429884,3719672⟩,
  ⟨3429824,3719617⟩,
  ⟨3429763,3719562⟩,
  ⟨3429703,3719507⟩,
  ⟨3429642,3719451⟩,
  ⟨3429582,3719396⟩,
  ⟨3429521,3719341⟩,
  ⟨3429461,3719286⟩,
  ⟨3429400,3719230⟩,
  ⟨3429340,3719175⟩,
  ⟨3429279,3719120⟩,
  ⟨3429219,3719065⟩,
  ⟨3429158,3719009⟩,
  ⟨3429098,3718954⟩
]

theorem screenA148300Block09120_09152 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09120 screenA148300Boundary09152 screenA148300Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9120 screenA148300Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09152_09184 : List CellEndpoint := [
  ⟨3429038,3718899⟩,
  ⟨3428977,3718844⟩,
  ⟨3428917,3718789⟩,
  ⟨3428856,3718733⟩,
  ⟨3428796,3718678⟩,
  ⟨3428736,3718623⟩,
  ⟨3428675,3718568⟩,
  ⟨3428615,3718513⟩,
  ⟨3428554,3718457⟩,
  ⟨3428494,3718402⟩,
  ⟨3428434,3718347⟩,
  ⟨3428373,3718292⟩,
  ⟨3428313,3718237⟩,
  ⟨3428253,3718182⟩,
  ⟨3428192,3718127⟩,
  ⟨3428132,3718071⟩,
  ⟨3428071,3718016⟩,
  ⟨3428011,3717961⟩,
  ⟨3427951,3717906⟩,
  ⟨3427891,3717851⟩,
  ⟨3427830,3717796⟩,
  ⟨3427770,3717741⟩,
  ⟨3427710,3717686⟩,
  ⟨3427649,3717631⟩,
  ⟨3427589,3717576⟩,
  ⟨3427529,3717520⟩,
  ⟨3427468,3717465⟩,
  ⟨3427408,3717410⟩,
  ⟨3427348,3717355⟩,
  ⟨3427288,3717300⟩,
  ⟨3427227,3717245⟩,
  ⟨3427167,3717190⟩
]

theorem screenA148300Block09152_09184 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09152 screenA148300Boundary09184 screenA148300Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9152 screenA148300Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows09184_09216 : List CellEndpoint := [
  ⟨3427107,3717135⟩,
  ⟨3427047,3717080⟩,
  ⟨3426986,3717025⟩,
  ⟨3426926,3716970⟩,
  ⟨3426866,3716915⟩,
  ⟨3426806,3716860⟩,
  ⟨3426745,3716805⟩,
  ⟨3426685,3716750⟩,
  ⟨3426625,3716695⟩,
  ⟨3426565,3716640⟩,
  ⟨3426505,3716585⟩,
  ⟨3426444,3716530⟩,
  ⟨3426384,3716475⟩,
  ⟨3426324,3716420⟩,
  ⟨3426264,3716365⟩,
  ⟨3426204,3716310⟩,
  ⟨3426143,3716255⟩,
  ⟨3426083,3716200⟩,
  ⟨3426023,3716145⟩,
  ⟨3425963,3716090⟩,
  ⟨3425903,3716035⟩,
  ⟨3425843,3715980⟩,
  ⟨3425783,3715925⟩,
  ⟨3425722,3715871⟩,
  ⟨3425662,3715816⟩,
  ⟨3425602,3715761⟩,
  ⟨3425542,3715706⟩,
  ⟨3425482,3715651⟩,
  ⟨3425422,3715596⟩,
  ⟨3425362,3715541⟩,
  ⟨3425302,3715486⟩,
  ⟨3425241,3715431⟩
]

theorem screenA148300Block09184_09216 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09184 screenA148300Boundary09216 screenA148300Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 9184 screenA148300Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows08704_08768 : List CellEndpoint := screenA148300Rows08704_08736++screenA148300Rows08736_08768
theorem screenA148300Block08704_08768 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08704 screenA148300Boundary08768 screenA148300Rows08704_08768 :=
  screenA148300Block08704_08736.append screenA148300Block08736_08768

def screenA148300Rows08768_08832 : List CellEndpoint := screenA148300Rows08768_08800++screenA148300Rows08800_08832
theorem screenA148300Block08768_08832 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08768 screenA148300Boundary08832 screenA148300Rows08768_08832 :=
  screenA148300Block08768_08800.append screenA148300Block08800_08832

def screenA148300Rows08704_08832 : List CellEndpoint := screenA148300Rows08704_08768++screenA148300Rows08768_08832
theorem screenA148300Block08704_08832 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08704 screenA148300Boundary08832 screenA148300Rows08704_08832 :=
  screenA148300Block08704_08768.append screenA148300Block08768_08832

def screenA148300Rows08832_08896 : List CellEndpoint := screenA148300Rows08832_08864++screenA148300Rows08864_08896
theorem screenA148300Block08832_08896 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08832 screenA148300Boundary08896 screenA148300Rows08832_08896 :=
  screenA148300Block08832_08864.append screenA148300Block08864_08896

def screenA148300Rows08896_08960 : List CellEndpoint := screenA148300Rows08896_08928++screenA148300Rows08928_08960
theorem screenA148300Block08896_08960 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08896 screenA148300Boundary08960 screenA148300Rows08896_08960 :=
  screenA148300Block08896_08928.append screenA148300Block08928_08960

def screenA148300Rows08832_08960 : List CellEndpoint := screenA148300Rows08832_08896++screenA148300Rows08896_08960
theorem screenA148300Block08832_08960 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08832 screenA148300Boundary08960 screenA148300Rows08832_08960 :=
  screenA148300Block08832_08896.append screenA148300Block08896_08960

def screenA148300Rows08704_08960 : List CellEndpoint := screenA148300Rows08704_08832++screenA148300Rows08832_08960
theorem screenA148300Block08704_08960 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08704 screenA148300Boundary08960 screenA148300Rows08704_08960 :=
  screenA148300Block08704_08832.append screenA148300Block08832_08960

def screenA148300Rows08960_09024 : List CellEndpoint := screenA148300Rows08960_08992++screenA148300Rows08992_09024
theorem screenA148300Block08960_09024 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08960 screenA148300Boundary09024 screenA148300Rows08960_09024 :=
  screenA148300Block08960_08992.append screenA148300Block08992_09024

def screenA148300Rows09024_09088 : List CellEndpoint := screenA148300Rows09024_09056++screenA148300Rows09056_09088
theorem screenA148300Block09024_09088 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09024 screenA148300Boundary09088 screenA148300Rows09024_09088 :=
  screenA148300Block09024_09056.append screenA148300Block09056_09088

def screenA148300Rows08960_09088 : List CellEndpoint := screenA148300Rows08960_09024++screenA148300Rows09024_09088
theorem screenA148300Block08960_09088 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08960 screenA148300Boundary09088 screenA148300Rows08960_09088 :=
  screenA148300Block08960_09024.append screenA148300Block09024_09088

def screenA148300Rows09088_09152 : List CellEndpoint := screenA148300Rows09088_09120++screenA148300Rows09120_09152
theorem screenA148300Block09088_09152 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09088 screenA148300Boundary09152 screenA148300Rows09088_09152 :=
  screenA148300Block09088_09120.append screenA148300Block09120_09152

def screenA148300Rows09152_09216 : List CellEndpoint := screenA148300Rows09152_09184++screenA148300Rows09184_09216
theorem screenA148300Block09152_09216 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09152 screenA148300Boundary09216 screenA148300Rows09152_09216 :=
  screenA148300Block09152_09184.append screenA148300Block09184_09216

def screenA148300Rows09088_09216 : List CellEndpoint := screenA148300Rows09088_09152++screenA148300Rows09152_09216
theorem screenA148300Block09088_09216 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09088 screenA148300Boundary09216 screenA148300Rows09088_09216 :=
  screenA148300Block09088_09152.append screenA148300Block09152_09216

def screenA148300Rows08960_09216 : List CellEndpoint := screenA148300Rows08960_09088++screenA148300Rows09088_09216
theorem screenA148300Block08960_09216 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08960 screenA148300Boundary09216 screenA148300Rows08960_09216 :=
  screenA148300Block08960_09088.append screenA148300Block09088_09216

def screenA148300Rows08704_09216 : List CellEndpoint := screenA148300Rows08704_08960++screenA148300Rows08960_09216
theorem screenA148300Block08704_09216 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08704 screenA148300Boundary09216 screenA148300Rows08704_09216 :=
  screenA148300Block08704_08960.append screenA148300Block08960_09216

end V8.RealModel.ScreenGrid
