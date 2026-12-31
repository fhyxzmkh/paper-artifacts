import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows11776_11808 : List CellEndpoint := [
  ⟨3215796,3523807⟩,
  ⟨3215746,3523762⟩,
  ⟨3215696,3523717⟩,
  ⟨3215645,3523672⟩,
  ⟨3215595,3523627⟩,
  ⟨3215544,3523582⟩,
  ⟨3215494,3523537⟩,
  ⟨3215444,3523492⟩,
  ⟨3215393,3523447⟩,
  ⟨3215343,3523402⟩,
  ⟨3215292,3523357⟩,
  ⟨3215242,3523312⟩,
  ⟨3215192,3523267⟩,
  ⟨3215141,3523222⟩,
  ⟨3215091,3523177⟩,
  ⟨3215040,3523132⟩,
  ⟨3214990,3523087⟩,
  ⟨3214940,3523042⟩,
  ⟨3214889,3522997⟩,
  ⟨3214839,3522952⟩,
  ⟨3214789,3522907⟩,
  ⟨3214738,3522863⟩,
  ⟨3214688,3522818⟩,
  ⟨3214638,3522773⟩,
  ⟨3214587,3522728⟩,
  ⟨3214537,3522683⟩,
  ⟨3214486,3522638⟩,
  ⟨3214436,3522593⟩,
  ⟨3214386,3522548⟩,
  ⟨3214335,3522503⟩,
  ⟨3214285,3522458⟩,
  ⟨3214235,3522413⟩
]

theorem screenA118500Block11776_11808 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11776 screenA118500Boundary11808 screenA118500Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11776 screenA118500Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11808_11840 : List CellEndpoint := [
  ⟨3214185,3522368⟩,
  ⟨3214134,3522324⟩,
  ⟨3214084,3522279⟩,
  ⟨3214034,3522234⟩,
  ⟨3213983,3522189⟩,
  ⟨3213933,3522144⟩,
  ⟨3213883,3522099⟩,
  ⟨3213832,3522054⟩,
  ⟨3213782,3522009⟩,
  ⟨3213732,3521965⟩,
  ⟨3213681,3521920⟩,
  ⟨3213631,3521875⟩,
  ⟨3213581,3521830⟩,
  ⟨3213531,3521785⟩,
  ⟨3213480,3521740⟩,
  ⟨3213430,3521695⟩,
  ⟨3213380,3521651⟩,
  ⟨3213330,3521606⟩,
  ⟨3213279,3521561⟩,
  ⟨3213229,3521516⟩,
  ⟨3213179,3521471⟩,
  ⟨3213129,3521426⟩,
  ⟨3213078,3521382⟩,
  ⟨3213028,3521337⟩,
  ⟨3212978,3521292⟩,
  ⟨3212928,3521247⟩,
  ⟨3212877,3521202⟩,
  ⟨3212827,3521157⟩,
  ⟨3212777,3521113⟩,
  ⟨3212727,3521068⟩,
  ⟨3212676,3521023⟩,
  ⟨3212626,3520978⟩
]

theorem screenA118500Block11808_11840 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11808 screenA118500Boundary11840 screenA118500Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11808 screenA118500Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11840_11872 : List CellEndpoint := [
  ⟨3212576,3520933⟩,
  ⟨3212526,3520889⟩,
  ⟨3212476,3520844⟩,
  ⟨3212425,3520799⟩,
  ⟨3212375,3520754⟩,
  ⟨3212325,3520710⟩,
  ⟨3212275,3520665⟩,
  ⟨3212225,3520620⟩,
  ⟨3212174,3520575⟩,
  ⟨3212124,3520530⟩,
  ⟨3212074,3520486⟩,
  ⟨3212024,3520441⟩,
  ⟨3211974,3520396⟩,
  ⟨3211924,3520351⟩,
  ⟨3211873,3520307⟩,
  ⟨3211823,3520262⟩,
  ⟨3211773,3520217⟩,
  ⟨3211723,3520172⟩,
  ⟨3211673,3520128⟩,
  ⟨3211623,3520083⟩,
  ⟨3211572,3520038⟩,
  ⟨3211522,3519994⟩,
  ⟨3211472,3519949⟩,
  ⟨3211422,3519904⟩,
  ⟨3211372,3519859⟩,
  ⟨3211322,3519815⟩,
  ⟨3211272,3519770⟩,
  ⟨3211221,3519725⟩,
  ⟨3211171,3519681⟩,
  ⟨3211121,3519636⟩,
  ⟨3211071,3519591⟩,
  ⟨3211021,3519546⟩
]

theorem screenA118500Block11840_11872 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11840 screenA118500Boundary11872 screenA118500Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11840 screenA118500Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11872_11904 : List CellEndpoint := [
  ⟨3210971,3519502⟩,
  ⟨3210921,3519457⟩,
  ⟨3210871,3519412⟩,
  ⟨3210820,3519368⟩,
  ⟨3210770,3519323⟩,
  ⟨3210720,3519278⟩,
  ⟨3210670,3519234⟩,
  ⟨3210620,3519189⟩,
  ⟨3210570,3519144⟩,
  ⟨3210520,3519100⟩,
  ⟨3210470,3519055⟩,
  ⟨3210420,3519010⟩,
  ⟨3210369,3518966⟩,
  ⟨3210319,3518921⟩,
  ⟨3210269,3518876⟩,
  ⟨3210219,3518832⟩,
  ⟨3210169,3518787⟩,
  ⟨3210119,3518743⟩,
  ⟨3210069,3518698⟩,
  ⟨3210019,3518653⟩,
  ⟨3209969,3518609⟩,
  ⟨3209919,3518564⟩,
  ⟨3209869,3518519⟩,
  ⟨3209819,3518475⟩,
  ⟨3209769,3518430⟩,
  ⟨3209719,3518386⟩,
  ⟨3209669,3518341⟩,
  ⟨3209619,3518296⟩,
  ⟨3209569,3518252⟩,
  ⟨3209519,3518207⟩,
  ⟨3209468,3518163⟩,
  ⟨3209418,3518118⟩
]

theorem screenA118500Block11872_11904 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11872 screenA118500Boundary11904 screenA118500Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11872 screenA118500Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11904_11936 : List CellEndpoint := [
  ⟨3209368,3518073⟩,
  ⟨3209318,3518029⟩,
  ⟨3209268,3517984⟩,
  ⟨3209218,3517940⟩,
  ⟨3209168,3517895⟩,
  ⟨3209118,3517851⟩,
  ⟨3209068,3517806⟩,
  ⟨3209018,3517761⟩,
  ⟨3208968,3517717⟩,
  ⟨3208918,3517672⟩,
  ⟨3208868,3517628⟩,
  ⟨3208818,3517583⟩,
  ⟨3208768,3517539⟩,
  ⟨3208718,3517494⟩,
  ⟨3208668,3517450⟩,
  ⟨3208619,3517405⟩,
  ⟨3208569,3517360⟩,
  ⟨3208519,3517316⟩,
  ⟨3208469,3517271⟩,
  ⟨3208419,3517227⟩,
  ⟨3208369,3517182⟩,
  ⟨3208319,3517138⟩,
  ⟨3208269,3517093⟩,
  ⟨3208219,3517049⟩,
  ⟨3208169,3517004⟩,
  ⟨3208119,3516960⟩,
  ⟨3208069,3516915⟩,
  ⟨3208019,3516871⟩,
  ⟨3207969,3516826⟩,
  ⟨3207919,3516782⟩,
  ⟨3207869,3516737⟩,
  ⟨3207819,3516693⟩
]

theorem screenA118500Block11904_11936 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11904 screenA118500Boundary11936 screenA118500Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11904 screenA118500Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11936_11968 : List CellEndpoint := [
  ⟨3207770,3516648⟩,
  ⟨3207720,3516604⟩,
  ⟨3207670,3516559⟩,
  ⟨3207620,3516515⟩,
  ⟨3207570,3516470⟩,
  ⟨3207520,3516426⟩,
  ⟨3207470,3516382⟩,
  ⟨3207420,3516337⟩,
  ⟨3207370,3516293⟩,
  ⟨3207320,3516248⟩,
  ⟨3207271,3516204⟩,
  ⟨3207221,3516159⟩,
  ⟨3207171,3516115⟩,
  ⟨3207121,3516070⟩,
  ⟨3207071,3516026⟩,
  ⟨3207021,3515982⟩,
  ⟨3206971,3515937⟩,
  ⟨3206921,3515893⟩,
  ⟨3206872,3515848⟩,
  ⟨3206822,3515804⟩,
  ⟨3206772,3515759⟩,
  ⟨3206722,3515715⟩,
  ⟨3206672,3515671⟩,
  ⟨3206622,3515626⟩,
  ⟨3206573,3515582⟩,
  ⟨3206523,3515537⟩,
  ⟨3206473,3515493⟩,
  ⟨3206423,3515449⟩,
  ⟨3206373,3515404⟩,
  ⟨3206323,3515360⟩,
  ⟨3206274,3515315⟩,
  ⟨3206224,3515271⟩
]

theorem screenA118500Block11936_11968 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11936 screenA118500Boundary11968 screenA118500Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11936 screenA118500Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11968_12000 : List CellEndpoint := [
  ⟨3206174,3515227⟩,
  ⟨3206124,3515182⟩,
  ⟨3206074,3515138⟩,
  ⟨3206025,3515094⟩,
  ⟨3205975,3515049⟩,
  ⟨3205925,3515005⟩,
  ⟨3205875,3514960⟩,
  ⟨3205825,3514916⟩,
  ⟨3205776,3514872⟩,
  ⟨3205726,3514827⟩,
  ⟨3205676,3514783⟩,
  ⟨3205626,3514739⟩,
  ⟨3205576,3514694⟩,
  ⟨3205527,3514650⟩,
  ⟨3205477,3514606⟩,
  ⟨3205427,3514561⟩,
  ⟨3205377,3514517⟩,
  ⟨3205328,3514473⟩,
  ⟨3205278,3514428⟩,
  ⟨3205228,3514384⟩,
  ⟨3205178,3514340⟩,
  ⟨3205129,3514295⟩,
  ⟨3205079,3514251⟩,
  ⟨3205029,3514207⟩,
  ⟨3204979,3514163⟩,
  ⟨3204930,3514118⟩,
  ⟨3204880,3514074⟩,
  ⟨3204830,3514030⟩,
  ⟨3204780,3513985⟩,
  ⟨3204731,3513941⟩,
  ⟨3204681,3513897⟩,
  ⟨3204631,3513853⟩
]

theorem screenA118500Block11968_12000 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11968 screenA118500Boundary12000 screenA118500Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11968 screenA118500Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12000_12032 : List CellEndpoint := [
  ⟨3204582,3513808⟩,
  ⟨3204532,3513764⟩,
  ⟨3204482,3513720⟩,
  ⟨3204432,3513675⟩,
  ⟨3204383,3513631⟩,
  ⟨3204333,3513587⟩,
  ⟨3204283,3513543⟩,
  ⟨3204234,3513498⟩,
  ⟨3204184,3513454⟩,
  ⟨3204134,3513410⟩,
  ⟨3204084,3513366⟩,
  ⟨3204035,3513321⟩,
  ⟨3203985,3513277⟩,
  ⟨3203935,3513233⟩,
  ⟨3203886,3513189⟩,
  ⟨3203836,3513145⟩,
  ⟨3203786,3513100⟩,
  ⟨3203737,3513056⟩,
  ⟨3203687,3513012⟩,
  ⟨3203637,3512968⟩,
  ⟨3203588,3512923⟩,
  ⟨3203538,3512879⟩,
  ⟨3203488,3512835⟩,
  ⟨3203439,3512791⟩,
  ⟨3203389,3512747⟩,
  ⟨3203339,3512702⟩,
  ⟨3203290,3512658⟩,
  ⟨3203240,3512614⟩,
  ⟨3203191,3512570⟩,
  ⟨3203141,3512526⟩,
  ⟨3203091,3512481⟩,
  ⟨3203042,3512437⟩
]

theorem screenA118500Block12000_12032 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12000 screenA118500Boundary12032 screenA118500Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12000 screenA118500Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12032_12064 : List CellEndpoint := [
  ⟨3202992,3512393⟩,
  ⟨3202942,3512349⟩,
  ⟨3202893,3512305⟩,
  ⟨3202843,3512261⟩,
  ⟨3202794,3512216⟩,
  ⟨3202744,3512172⟩,
  ⟨3202694,3512128⟩,
  ⟨3202645,3512084⟩,
  ⟨3202595,3512040⟩,
  ⟨3202546,3511996⟩,
  ⟨3202496,3511952⟩,
  ⟨3202446,3511907⟩,
  ⟨3202397,3511863⟩,
  ⟨3202347,3511819⟩,
  ⟨3202298,3511775⟩,
  ⟨3202248,3511731⟩,
  ⟨3202199,3511687⟩,
  ⟨3202149,3511643⟩,
  ⟨3202099,3511599⟩,
  ⟨3202050,3511554⟩,
  ⟨3202000,3511510⟩,
  ⟨3201951,3511466⟩,
  ⟨3201901,3511422⟩,
  ⟨3201852,3511378⟩,
  ⟨3201802,3511334⟩,
  ⟨3201753,3511290⟩,
  ⟨3201703,3511246⟩,
  ⟨3201654,3511202⟩,
  ⟨3201604,3511158⟩,
  ⟨3201555,3511113⟩,
  ⟨3201505,3511069⟩,
  ⟨3201455,3511025⟩
]

theorem screenA118500Block12032_12064 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12032 screenA118500Boundary12064 screenA118500Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12032 screenA118500Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12064_12096 : List CellEndpoint := [
  ⟨3201406,3510981⟩,
  ⟨3201356,3510937⟩,
  ⟨3201307,3510893⟩,
  ⟨3201257,3510849⟩,
  ⟨3201208,3510805⟩,
  ⟨3201158,3510761⟩,
  ⟨3201109,3510717⟩,
  ⟨3201059,3510673⟩,
  ⟨3201010,3510629⟩,
  ⟨3200960,3510585⟩,
  ⟨3200911,3510541⟩,
  ⟨3200861,3510497⟩,
  ⟨3200812,3510453⟩,
  ⟨3200763,3510409⟩,
  ⟨3200713,3510365⟩,
  ⟨3200664,3510321⟩,
  ⟨3200614,3510277⟩,
  ⟨3200565,3510232⟩,
  ⟨3200515,3510188⟩,
  ⟨3200466,3510144⟩,
  ⟨3200416,3510100⟩,
  ⟨3200367,3510056⟩,
  ⟨3200317,3510012⟩,
  ⟨3200268,3509968⟩,
  ⟨3200218,3509924⟩,
  ⟨3200169,3509880⟩,
  ⟨3200120,3509836⟩,
  ⟨3200070,3509792⟩,
  ⟨3200021,3509749⟩,
  ⟨3199971,3509705⟩,
  ⟨3199922,3509661⟩,
  ⟨3199872,3509617⟩
]

theorem screenA118500Block12064_12096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12064 screenA118500Boundary12096 screenA118500Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12064 screenA118500Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12096_12128 : List CellEndpoint := [
  ⟨3199823,3509573⟩,
  ⟨3199773,3509529⟩,
  ⟨3199724,3509485⟩,
  ⟨3199675,3509441⟩,
  ⟨3199625,3509397⟩,
  ⟨3199576,3509353⟩,
  ⟨3199526,3509309⟩,
  ⟨3199477,3509265⟩,
  ⟨3199428,3509221⟩,
  ⟨3199378,3509177⟩,
  ⟨3199329,3509133⟩,
  ⟨3199279,3509089⟩,
  ⟨3199230,3509045⟩,
  ⟨3199181,3509001⟩,
  ⟨3199131,3508957⟩,
  ⟨3199082,3508913⟩,
  ⟨3199033,3508869⟩,
  ⟨3198983,3508826⟩,
  ⟨3198934,3508782⟩,
  ⟨3198884,3508738⟩,
  ⟨3198835,3508694⟩,
  ⟨3198786,3508650⟩,
  ⟨3198736,3508606⟩,
  ⟨3198687,3508562⟩,
  ⟨3198638,3508518⟩,
  ⟨3198588,3508474⟩,
  ⟨3198539,3508430⟩,
  ⟨3198490,3508387⟩,
  ⟨3198440,3508343⟩,
  ⟨3198391,3508299⟩,
  ⟨3198342,3508255⟩,
  ⟨3198292,3508211⟩
]

theorem screenA118500Block12096_12128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12096 screenA118500Boundary12128 screenA118500Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12096 screenA118500Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12128_12160 : List CellEndpoint := [
  ⟨3198243,3508167⟩,
  ⟨3198194,3508123⟩,
  ⟨3198144,3508079⟩,
  ⟨3198095,3508036⟩,
  ⟨3198046,3507992⟩,
  ⟨3197996,3507948⟩,
  ⟨3197947,3507904⟩,
  ⟨3197898,3507860⟩,
  ⟨3197849,3507816⟩,
  ⟨3197799,3507772⟩,
  ⟨3197750,3507729⟩,
  ⟨3197701,3507685⟩,
  ⟨3197651,3507641⟩,
  ⟨3197602,3507597⟩,
  ⟨3197553,3507553⟩,
  ⟨3197504,3507510⟩,
  ⟨3197454,3507466⟩,
  ⟨3197405,3507422⟩,
  ⟨3197356,3507378⟩,
  ⟨3197306,3507334⟩,
  ⟨3197257,3507290⟩,
  ⟨3197208,3507247⟩,
  ⟨3197159,3507203⟩,
  ⟨3197109,3507159⟩,
  ⟨3197060,3507115⟩,
  ⟨3197011,3507071⟩,
  ⟨3196962,3507028⟩,
  ⟨3196912,3506984⟩,
  ⟨3196863,3506940⟩,
  ⟨3196814,3506896⟩,
  ⟨3196765,3506853⟩,
  ⟨3196715,3506809⟩
]

theorem screenA118500Block12128_12160 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12128 screenA118500Boundary12160 screenA118500Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12128 screenA118500Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12160_12192 : List CellEndpoint := [
  ⟨3196666,3506765⟩,
  ⟨3196617,3506721⟩,
  ⟨3196568,3506677⟩,
  ⟨3196519,3506634⟩,
  ⟨3196469,3506590⟩,
  ⟨3196420,3506546⟩,
  ⟨3196371,3506502⟩,
  ⟨3196322,3506459⟩,
  ⟨3196273,3506415⟩,
  ⟨3196223,3506371⟩,
  ⟨3196174,3506327⟩,
  ⟨3196125,3506284⟩,
  ⟨3196076,3506240⟩,
  ⟨3196027,3506196⟩,
  ⟨3195977,3506153⟩,
  ⟨3195928,3506109⟩,
  ⟨3195879,3506065⟩,
  ⟨3195830,3506021⟩,
  ⟨3195781,3505978⟩,
  ⟨3195731,3505934⟩,
  ⟨3195682,3505890⟩,
  ⟨3195633,3505847⟩,
  ⟨3195584,3505803⟩,
  ⟨3195535,3505759⟩,
  ⟨3195486,3505715⟩,
  ⟨3195437,3505672⟩,
  ⟨3195387,3505628⟩,
  ⟨3195338,3505584⟩,
  ⟨3195289,3505541⟩,
  ⟨3195240,3505497⟩,
  ⟨3195191,3505453⟩,
  ⟨3195142,3505410⟩
]

theorem screenA118500Block12160_12192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12160 screenA118500Boundary12192 screenA118500Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12160 screenA118500Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12192_12224 : List CellEndpoint := [
  ⟨3195093,3505366⟩,
  ⟨3195043,3505322⟩,
  ⟨3194994,3505279⟩,
  ⟨3194945,3505235⟩,
  ⟨3194896,3505191⟩,
  ⟨3194847,3505148⟩,
  ⟨3194798,3505104⟩,
  ⟨3194749,3505060⟩,
  ⟨3194700,3505017⟩,
  ⟨3194651,3504973⟩,
  ⟨3194601,3504929⟩,
  ⟨3194552,3504886⟩,
  ⟨3194503,3504842⟩,
  ⟨3194454,3504799⟩,
  ⟨3194405,3504755⟩,
  ⟨3194356,3504711⟩,
  ⟨3194307,3504668⟩,
  ⟨3194258,3504624⟩,
  ⟨3194209,3504580⟩,
  ⟨3194160,3504537⟩,
  ⟨3194111,3504493⟩,
  ⟨3194061,3504450⟩,
  ⟨3194012,3504406⟩,
  ⟨3193963,3504362⟩,
  ⟨3193914,3504319⟩,
  ⟨3193865,3504275⟩,
  ⟨3193816,3504232⟩,
  ⟨3193767,3504188⟩,
  ⟨3193718,3504144⟩,
  ⟨3193669,3504101⟩,
  ⟨3193620,3504057⟩,
  ⟨3193571,3504014⟩
]

theorem screenA118500Block12192_12224 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12192 screenA118500Boundary12224 screenA118500Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12192 screenA118500Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12224_12256 : List CellEndpoint := [
  ⟨3193522,3503970⟩,
  ⟨3193473,3503927⟩,
  ⟨3193424,3503883⟩,
  ⟨3193375,3503839⟩,
  ⟨3193326,3503796⟩,
  ⟨3193277,3503752⟩,
  ⟨3193228,3503709⟩,
  ⟨3193179,3503665⟩,
  ⟨3193130,3503622⟩,
  ⟨3193081,3503578⟩,
  ⟨3193032,3503535⟩,
  ⟨3192983,3503491⟩,
  ⟨3192934,3503448⟩,
  ⟨3192885,3503404⟩,
  ⟨3192836,3503360⟩,
  ⟨3192787,3503317⟩,
  ⟨3192738,3503273⟩,
  ⟨3192689,3503230⟩,
  ⟨3192640,3503186⟩,
  ⟨3192591,3503143⟩,
  ⟨3192542,3503099⟩,
  ⟨3192493,3503056⟩,
  ⟨3192444,3503012⟩,
  ⟨3192395,3502969⟩,
  ⟨3192346,3502925⟩,
  ⟨3192297,3502882⟩,
  ⟨3192248,3502838⟩,
  ⟨3192199,3502795⟩,
  ⟨3192150,3502751⟩,
  ⟨3192101,3502708⟩,
  ⟨3192052,3502664⟩,
  ⟨3192003,3502621⟩
]

theorem screenA118500Block12224_12256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12224 screenA118500Boundary12256 screenA118500Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12224 screenA118500Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows12256_12288 : List CellEndpoint := [
  ⟨3191954,3502577⟩,
  ⟨3191905,3502534⟩,
  ⟨3191856,3502491⟩,
  ⟨3191808,3502447⟩,
  ⟨3191759,3502404⟩,
  ⟨3191710,3502360⟩,
  ⟨3191661,3502317⟩,
  ⟨3191612,3502273⟩,
  ⟨3191563,3502230⟩,
  ⟨3191514,3502186⟩,
  ⟨3191465,3502143⟩,
  ⟨3191416,3502099⟩,
  ⟨3191367,3502056⟩,
  ⟨3191318,3502013⟩,
  ⟨3191270,3501969⟩,
  ⟨3191221,3501926⟩,
  ⟨3191172,3501882⟩,
  ⟨3191123,3501839⟩,
  ⟨3191074,3501795⟩,
  ⟨3191025,3501752⟩,
  ⟨3190976,3501709⟩,
  ⟨3190927,3501665⟩,
  ⟨3190878,3501622⟩,
  ⟨3190830,3501578⟩,
  ⟨3190781,3501535⟩,
  ⟨3190732,3501492⟩,
  ⟨3190683,3501448⟩,
  ⟨3190634,3501405⟩,
  ⟨3190585,3501361⟩,
  ⟨3190536,3501318⟩,
  ⟨3190488,3501275⟩,
  ⟨3190439,3501231⟩
]

theorem screenA118500Block12256_12288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12256 screenA118500Boundary12288 screenA118500Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 12256 screenA118500Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11776_11840 : List CellEndpoint := screenA118500Rows11776_11808++screenA118500Rows11808_11840
theorem screenA118500Block11776_11840 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11776 screenA118500Boundary11840 screenA118500Rows11776_11840 :=
  screenA118500Block11776_11808.append screenA118500Block11808_11840

def screenA118500Rows11840_11904 : List CellEndpoint := screenA118500Rows11840_11872++screenA118500Rows11872_11904
theorem screenA118500Block11840_11904 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11840 screenA118500Boundary11904 screenA118500Rows11840_11904 :=
  screenA118500Block11840_11872.append screenA118500Block11872_11904

def screenA118500Rows11776_11904 : List CellEndpoint := screenA118500Rows11776_11840++screenA118500Rows11840_11904
theorem screenA118500Block11776_11904 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11776 screenA118500Boundary11904 screenA118500Rows11776_11904 :=
  screenA118500Block11776_11840.append screenA118500Block11840_11904

def screenA118500Rows11904_11968 : List CellEndpoint := screenA118500Rows11904_11936++screenA118500Rows11936_11968
theorem screenA118500Block11904_11968 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11904 screenA118500Boundary11968 screenA118500Rows11904_11968 :=
  screenA118500Block11904_11936.append screenA118500Block11936_11968

def screenA118500Rows11968_12032 : List CellEndpoint := screenA118500Rows11968_12000++screenA118500Rows12000_12032
theorem screenA118500Block11968_12032 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11968 screenA118500Boundary12032 screenA118500Rows11968_12032 :=
  screenA118500Block11968_12000.append screenA118500Block12000_12032

def screenA118500Rows11904_12032 : List CellEndpoint := screenA118500Rows11904_11968++screenA118500Rows11968_12032
theorem screenA118500Block11904_12032 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11904 screenA118500Boundary12032 screenA118500Rows11904_12032 :=
  screenA118500Block11904_11968.append screenA118500Block11968_12032

def screenA118500Rows11776_12032 : List CellEndpoint := screenA118500Rows11776_11904++screenA118500Rows11904_12032
theorem screenA118500Block11776_12032 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11776 screenA118500Boundary12032 screenA118500Rows11776_12032 :=
  screenA118500Block11776_11904.append screenA118500Block11904_12032

def screenA118500Rows12032_12096 : List CellEndpoint := screenA118500Rows12032_12064++screenA118500Rows12064_12096
theorem screenA118500Block12032_12096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12032 screenA118500Boundary12096 screenA118500Rows12032_12096 :=
  screenA118500Block12032_12064.append screenA118500Block12064_12096

def screenA118500Rows12096_12160 : List CellEndpoint := screenA118500Rows12096_12128++screenA118500Rows12128_12160
theorem screenA118500Block12096_12160 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12096 screenA118500Boundary12160 screenA118500Rows12096_12160 :=
  screenA118500Block12096_12128.append screenA118500Block12128_12160

def screenA118500Rows12032_12160 : List CellEndpoint := screenA118500Rows12032_12096++screenA118500Rows12096_12160
theorem screenA118500Block12032_12160 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12032 screenA118500Boundary12160 screenA118500Rows12032_12160 :=
  screenA118500Block12032_12096.append screenA118500Block12096_12160

def screenA118500Rows12160_12224 : List CellEndpoint := screenA118500Rows12160_12192++screenA118500Rows12192_12224
theorem screenA118500Block12160_12224 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12160 screenA118500Boundary12224 screenA118500Rows12160_12224 :=
  screenA118500Block12160_12192.append screenA118500Block12192_12224

def screenA118500Rows12224_12288 : List CellEndpoint := screenA118500Rows12224_12256++screenA118500Rows12256_12288
theorem screenA118500Block12224_12288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12224 screenA118500Boundary12288 screenA118500Rows12224_12288 :=
  screenA118500Block12224_12256.append screenA118500Block12256_12288

def screenA118500Rows12160_12288 : List CellEndpoint := screenA118500Rows12160_12224++screenA118500Rows12224_12288
theorem screenA118500Block12160_12288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12160 screenA118500Boundary12288 screenA118500Rows12160_12288 :=
  screenA118500Block12160_12224.append screenA118500Block12224_12288

def screenA118500Rows12032_12288 : List CellEndpoint := screenA118500Rows12032_12160++screenA118500Rows12160_12288
theorem screenA118500Block12032_12288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12032 screenA118500Boundary12288 screenA118500Rows12032_12288 :=
  screenA118500Block12032_12160.append screenA118500Block12160_12288

def screenA118500Rows11776_12288 : List CellEndpoint := screenA118500Rows11776_12032++screenA118500Rows12032_12288
theorem screenA118500Block11776_12288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11776 screenA118500Boundary12288 screenA118500Rows11776_12288 :=
  screenA118500Block11776_12032.append screenA118500Block12032_12288

end V8.RealModel.ScreenGrid
