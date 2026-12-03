import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0720
def c11017 : Cut := ⟨11017,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f11017 : AnnotatedLeaf := [⟨⟨1350367239956480,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9933182078214812,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25811069625700795,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12960134617318589,[0, 6, 2, 10, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13991057788391346,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8011782688345911,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t11017 : CornerProof.Search := .done
theorem check11017 : FifthStrict.CornerKernel.rawCheck f11017 t11017 c11017.box = true := by decide +kernel
theorem area11017 : StrictCut c11017 := physical c11017 f11017 t11017 check11017
def c11086 : Cut := ⟨11086,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11086 : AnnotatedLeaf := [⟨⟨11980128987588482,[4, 0, 5, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨2252481622640034,[2, 10, 1, 7, 4, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨6903814017537466,[9, 5, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7600869278358855,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32805178484112961,[5, 6, 10, 1, 7, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨10515121647690133,[9, 2, 1, 7, 12]⟩,.terminal⟩]
def t11086 : CornerProof.Search := .done
theorem check11086 : FifthStrict.CornerKernel.rawCheck f11086 t11086 c11086.box = true := by decide +kernel
theorem area11086 : StrictCut c11086 := physical c11086 f11086 t11086 check11086
def c11087 : Cut := ⟨11087,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11087 : AnnotatedLeaf := [⟨⟨11980128987588482,[4, 0, 5, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨2252481622640034,[2, 10, 1, 7, 4, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨6903814017537466,[9, 5, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7600869278358855,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32805178484112961,[5, 6, 10, 1, 7, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨10515121647690133,[9, 2, 1, 7, 12]⟩,.terminal⟩]
def t11087 : CornerProof.Search := .done
theorem check11087 : FifthStrict.CornerKernel.rawCheck f11087 t11087 c11087.box = true := by decide +kernel
theorem area11087 : StrictCut c11087 := physical c11087 f11087 t11087 check11087
def c11136 : Cut := ⟨11136,[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-20660645195810552,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]⟩
def f11136 : AnnotatedLeaf := [⟨⟨19318203571972669,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨20375972158961304,[9, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10846762689024430,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨3657405899477678,[2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10445551697971177,[9, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨7413698020520675,[2, 1, 11, 4, 7, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t11136 : CornerProof.Search := .done
theorem check11136 : FifthStrict.CornerKernel.rawCheck f11136 t11136 c11136.box = true := by decide +kernel
theorem area11136 : StrictCut c11136 := physical c11136 f11136 t11136 check11136
def c11214 : Cut := ⟨11214,[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-5381801554707744),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f11214 : AnnotatedLeaf := [⟨⟨25929853156954,[0, 7, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨39163590589989,[0, 8, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10895711412654395,[0, 2, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨26780684151311457,[2, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13160777461747590,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21155327568467548,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11214 : CornerProof.Search := .done
theorem check11214 : FifthStrict.CornerKernel.rawCheck f11214 t11214 c11214.box = true := by decide +kernel
theorem area11214 : StrictCut c11214 := physical c11214 f11214 t11214 check11214
def c11223 : Cut := ⟨11223,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11223 : AnnotatedLeaf := [⟨⟨9036267711485188,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4524706445061003,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨3172687647751559,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3386321408268188,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29261297997744047,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22676312827617949,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 8 true) .terminal .terminal))⟩]
def t11223 : CornerProof.Search := .done
theorem check11223 : FifthStrict.CornerKernel.rawCheck f11223 t11223 c11223.box = true := by decide +kernel
theorem area11223 : StrictCut c11223 := physical c11223 f11223 t11223 check11223
def c11225 : Cut := ⟨11225,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11225 : AnnotatedLeaf := [⟨⟨9036267711485188,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4524706445061003,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨3172687647751559,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3386321408268188,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29261297997744047,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22676312827617949,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 8 true) .terminal .terminal))⟩]
def t11225 : CornerProof.Search := .done
theorem check11225 : FifthStrict.CornerKernel.rawCheck f11225 t11225 c11225.box = true := by decide +kernel
theorem area11225 : StrictCut c11225 := physical c11225 f11225 t11225 check11225
def c11285 : Cut := ⟨11285,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11285 : AnnotatedLeaf := [⟨⟨11171303607387794,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8526661643678452,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1926391970408013,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨16269651988255758,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11699339278597127,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22464245549600789,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t11285 : CornerProof.Search := .done
theorem check11285 : FifthStrict.CornerKernel.rawCheck f11285 t11285 c11285.box = true := by decide +kernel
theorem area11285 : StrictCut c11285 := physical c11285 f11285 t11285 check11285
def c11305 : Cut := ⟨11305,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11305 : AnnotatedLeaf := [⟨⟨21330487978301111,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4947891331883235,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14351045552653166,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12870337151244329,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16244147635191598,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2313684388654495,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11305 : CornerProof.Search := .done
theorem check11305 : FifthStrict.CornerKernel.rawCheck f11305 t11305 c11305.box = true := by decide +kernel
theorem area11305 : StrictCut c11305 := physical c11305 f11305 t11305 check11305
def c11377 : Cut := ⟨11377,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(1768559438007110,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-3229080932824647,0)]⟩
def f11377 : AnnotatedLeaf := [⟨⟨7486953932347453,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2897565704049538,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22785643748057782,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8015727833607705,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13087430973525105,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17784271846340349,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t11377 : CornerProof.Search := .done
theorem check11377 : FifthStrict.CornerKernel.rawCheck f11377 t11377 c11377.box = true := by decide +kernel
theorem area11377 : StrictCut c11377 := physical c11377 f11377 t11377 check11377
def c11418 : Cut := ⟨11418,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def f11418 : AnnotatedLeaf := [⟨⟨21561450149245615,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12192000147510984,[0, 9, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7071500613717415,[0, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21133428256833105,[0, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1051311361871707,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9047903508749106,[0, 9, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t11418 : CornerProof.Search := .done
theorem check11418 : FifthStrict.CornerKernel.rawCheck f11418 t11418 c11418.box = true := by decide +kernel
theorem area11418 : StrictCut c11418 := physical c11418 f11418 t11418 check11418
def c11436 : Cut := ⟨11436,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11436 : AnnotatedLeaf := [⟨⟨13033776240486118,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8318118751966968,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7614354280622301,[0, 9, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12272262867724417,[0, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22410587718085257,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8408494179042872,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t11436 : CornerProof.Search := .done
theorem check11436 : FifthStrict.CornerKernel.rawCheck f11436 t11436 c11436.box = true := by decide +kernel
theorem area11436 : StrictCut c11436 := physical c11436 f11436 t11436 check11436
def c11496 : Cut := ⟨11496,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-24390775005898)]⟩
def f11496 : AnnotatedLeaf := [⟨⟨3369062317476671,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨1164581647136700,[12, 0, 6, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩,⟨⟨18764535410532441,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4836905698693321,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36617063146454344,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7305445817634456,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t11496 : CornerProof.Search := .done
theorem check11496 : FifthStrict.CornerKernel.rawCheck f11496 t11496 c11496.box = true := by decide +kernel
theorem area11496 : StrictCut c11496 := physical c11496 f11496 t11496 check11496
def c11530 : Cut := ⟨11530,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f11530 : AnnotatedLeaf := [⟨⟨27497410486786854,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17064645769165678,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6625884778856635,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4220516541333695,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14685532076318427,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1963604385466644,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t11530 : CornerProof.Search := .done
theorem check11530 : FifthStrict.CornerKernel.rawCheck f11530 t11530 c11530.box = true := by decide +kernel
theorem area11530 : StrictCut c11530 := physical c11530 f11530 t11530 check11530
def c11575 : Cut := ⟨11575,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f11575 : AnnotatedLeaf := [⟨⟨2468181634879335,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6698815278588738,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2352035890159677,[0, 9, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6137201272960889,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨40213235403826783,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14188124557512510,[0, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t11575 : CornerProof.Search := .done
theorem check11575 : FifthStrict.CornerKernel.rawCheck f11575 t11575 c11575.box = true := by decide +kernel
theorem area11575 : StrictCut c11575 := physical c11575 f11575 t11575 check11575
def c11602 : Cut := ⟨11602,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f11602 : AnnotatedLeaf := [⟨⟨8435951661629382,[2, 1, 8, 5, 12, 0, 6]⟩,.terminal⟩,⟨⟨14082944119190924,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21758641829926946,[2, 7, 10, 1, 8, 4, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨3802083140589113,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨17596028244983724,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6381945041607845,[2, 7, 1, 8, 4, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def t11602 : CornerProof.Search := .done
theorem check11602 : FifthStrict.CornerKernel.rawCheck f11602 t11602 c11602.box = true := by decide +kernel
theorem area11602 : StrictCut c11602 := physical c11602 f11602 t11602 check11602
def c11979 : Cut := ⟨11979,[(58951981266903670,61310060517579817),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f11979 : AnnotatedLeaf := [⟨⟨4721986744071052,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1262310554111067,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25469479952304061,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21494611131777713,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14184777424396631,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4924428231267409,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t11979 : CornerProof.Search := .done
theorem check11979 : FifthStrict.CornerKernel.rawCheck f11979 t11979 c11979.box = true := by decide +kernel
theorem area11979 : StrictCut c11979 := physical c11979 f11979 t11979 check11979
def c11981 : Cut := ⟨11981,[(58951981266903670,61310060517579817),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f11981 : AnnotatedLeaf := [⟨⟨4721986744071052,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1262310554111067,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25469479952304061,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21494611131777713,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨14184777424396631,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨4924428231267409,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t11981 : CornerProof.Search := .done
theorem check11981 : FifthStrict.CornerKernel.rawCheck f11981 t11981 c11981.box = true := by decide +kernel
theorem area11981 : StrictCut c11981 := physical c11981 f11981 t11981 check11981
def cuts : List Cut := [c11017,c11086,c11087,c11136,c11214,c11223,c11225,c11285,c11305,c11377,c11418,c11436,c11496,c11530,c11575,c11602,c11979,c11981]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11017
  · exact area11086
  · exact area11087
  · exact area11136
  · exact area11214
  · exact area11223
  · exact area11225
  · exact area11285
  · exact area11305
  · exact area11377
  · exact area11418
  · exact area11436
  · exact area11496
  · exact area11530
  · exact area11575
  · exact area11602
  · exact area11979
  · exact area11981
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0720
