import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0279
def c15278 : Cut := ⟨15278,[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f15278 : AnnotatedLeaf := [⟨⟨4110831916951874,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17651415458811553,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨50295346662164508,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15278 : CornerProof.Search := .done
def c15288 : Cut := ⟨15288,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15288 : AnnotatedLeaf := [⟨⟨7386382564501583,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨42528693159399453,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨22142518314026899,[0, 2, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t15288 : CornerProof.Search := .done
def c15312 : Cut := ⟨15312,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15312 : AnnotatedLeaf := [⟨⟨19496189864471617,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨32316581663502843,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨20244822509953474,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t15312 : CornerProof.Search := .done
def c15325 : Cut := ⟨15325,[(70152857707615368,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f15325 : AnnotatedLeaf := [⟨⟨35774689228238540,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨15268599717361594,[4, 0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨21014305092327800,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t15325 : CornerProof.Search := .done
def c15327 : Cut := ⟨15327,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f15327 : AnnotatedLeaf := [⟨⟨21418736315839872,[6, 2, 1, 8, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨23300382968426883,[12, 0, 9, 6, 2, 1]⟩,(.rotate 4 .terminal)⟩,⟨⟨27338474753661179,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t15327 : CornerProof.Search := .done
def c15333 : Cut := ⟨15333,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f15333 : AnnotatedLeaf := [⟨⟨21418736315839872,[6, 2, 1, 8, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨23300382968426883,[12, 0, 9, 6, 2, 1]⟩,(.rotate 4 .terminal)⟩,⟨⟨27338474753661179,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t15333 : CornerProof.Search := .done
def c15343 : Cut := ⟨15343,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f15343 : AnnotatedLeaf := [⟨⟨21770467756386621,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3893791557295041,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46393334724246273,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t15343 : CornerProof.Search := .done
def c15363 : Cut := ⟨15363,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f15363 : AnnotatedLeaf := [⟨⟨4321498918309576,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨49685470159136965,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18050624960481394,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t15363 : CornerProof.Search := .done
def c15365 : Cut := ⟨15365,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f15365 : AnnotatedLeaf := [⟨⟨1090241702029797,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨25160802487798667,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨45806549848099471,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t15365 : CornerProof.Search := .done
def c15403 : Cut := ⟨15403,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f15403 : AnnotatedLeaf := [⟨⟨27070750437914818,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20757127236507920,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨24229716363505197,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t15403 : CornerProof.Search := .done
def c15429 : Cut := ⟨15429,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f15429 : AnnotatedLeaf := [⟨⟨28909218713813318,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1092347873445931,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨42056027450668685,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t15429 : CornerProof.Search := .done
def c15456 : Cut := ⟨15456,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15456 : AnnotatedLeaf := [⟨⟨18313179270322353,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33673019177945900,[0, 9, 6, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20071395589659682,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t15456 : CornerProof.Search := .done
def c15459 : Cut := ⟨15459,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15459 : AnnotatedLeaf := [⟨⟨18313179270322353,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33673019177945900,[0, 9, 6, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20071395589659682,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t15459 : CornerProof.Search := .done
def c15497 : Cut := ⟨15497,[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10148927332689987),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f15497 : AnnotatedLeaf := [⟨⟨27322781861997292,[9, 5, 2, 6, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3815433823695189,[4, 9, 5, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40919378352235454,[4, 5, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t15497 : CornerProof.Search := .done
def c15520 : Cut := ⟨15520,[(56593902016227524,58951981266903670),(84890853024341283,113187804032455044),(0,7074237752028440),(10878787173485113,19037877553598947),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15520 : AnnotatedLeaf := [⟨⟨1316135269752079,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨47013948767296436,[2, 10, 3, 1, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23727510000879419,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t15520 : CornerProof.Search := .done
def c15521 : Cut := ⟨15521,[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-9418152720738551,-9149062643003164),(5099431487571146,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15521 : AnnotatedLeaf := [⟨⟨20113039783037467,[0, 8, 5, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12493318717249094,[0, 8, 5, 3, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨39451235537641374,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15521 : CornerProof.Search := .done
def c15522 : Cut := ⟨15522,[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15522 : AnnotatedLeaf := [⟨⟨5481434797350451,[0, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19627064253470222,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46949094987107262,[0, 8, 5, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t15522 : CornerProof.Search := .done
def c15530 : Cut := ⟨15530,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f15530 : AnnotatedLeaf := [⟨⟨6964884341694085,[2, 12, 1, 7, 0, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨16887373927711616,[5, 12, 3, 7, 0, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨48205335768522234,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t15530 : CornerProof.Search := .done
def cuts : List Cut := [c15278,c15288,c15312,c15325,c15327,c15333,c15343,c15363,c15365,c15403,c15429,c15456,c15459,c15497,c15520,c15521,c15522,c15530]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15278,t15278,c15278.box),(f15288,t15288,c15288.box),(f15312,t15312,c15312.box),(f15325,t15325,c15325.box),(f15327,t15327,c15327.box),(f15333,t15333,c15333.box),(f15343,t15343,c15343.box),(f15363,t15363,c15363.box),(f15365,t15365,c15365.box),(f15403,t15403,c15403.box),(f15429,t15429,c15429.box),(f15456,t15456,c15456.box),(f15459,t15459,c15459.box),(f15497,t15497,c15497.box),(f15520,t15520,c15520.box),(f15521,t15521,c15521.box),(f15522,t15522,c15522.box),(f15530,t15530,c15530.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15278 : FifthStrict.CornerKernel.rawCheck f15278 t15278 c15278.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15278 : StrictCut c15278 := physical c15278 f15278 t15278 check15278
theorem check15288 : FifthStrict.CornerKernel.rawCheck f15288 t15288 c15288.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15288 : StrictCut c15288 := physical c15288 f15288 t15288 check15288
theorem check15312 : FifthStrict.CornerKernel.rawCheck f15312 t15312 c15312.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15312 : StrictCut c15312 := physical c15312 f15312 t15312 check15312
theorem check15325 : FifthStrict.CornerKernel.rawCheck f15325 t15325 c15325.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15325 : StrictCut c15325 := physical c15325 f15325 t15325 check15325
theorem check15327 : FifthStrict.CornerKernel.rawCheck f15327 t15327 c15327.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15327 : StrictCut c15327 := physical c15327 f15327 t15327 check15327
theorem check15333 : FifthStrict.CornerKernel.rawCheck f15333 t15333 c15333.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15333 : StrictCut c15333 := physical c15333 f15333 t15333 check15333
theorem check15343 : FifthStrict.CornerKernel.rawCheck f15343 t15343 c15343.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15343 : StrictCut c15343 := physical c15343 f15343 t15343 check15343
theorem check15363 : FifthStrict.CornerKernel.rawCheck f15363 t15363 c15363.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15363 : StrictCut c15363 := physical c15363 f15363 t15363 check15363
theorem check15365 : FifthStrict.CornerKernel.rawCheck f15365 t15365 c15365.box = true := check_of_batch batchCheckOK 8 rfl
theorem area15365 : StrictCut c15365 := physical c15365 f15365 t15365 check15365
theorem check15403 : FifthStrict.CornerKernel.rawCheck f15403 t15403 c15403.box = true := check_of_batch batchCheckOK 9 rfl
theorem area15403 : StrictCut c15403 := physical c15403 f15403 t15403 check15403
theorem check15429 : FifthStrict.CornerKernel.rawCheck f15429 t15429 c15429.box = true := check_of_batch batchCheckOK 10 rfl
theorem area15429 : StrictCut c15429 := physical c15429 f15429 t15429 check15429
theorem check15456 : FifthStrict.CornerKernel.rawCheck f15456 t15456 c15456.box = true := check_of_batch batchCheckOK 11 rfl
theorem area15456 : StrictCut c15456 := physical c15456 f15456 t15456 check15456
theorem check15459 : FifthStrict.CornerKernel.rawCheck f15459 t15459 c15459.box = true := check_of_batch batchCheckOK 12 rfl
theorem area15459 : StrictCut c15459 := physical c15459 f15459 t15459 check15459
theorem check15497 : FifthStrict.CornerKernel.rawCheck f15497 t15497 c15497.box = true := check_of_batch batchCheckOK 13 rfl
theorem area15497 : StrictCut c15497 := physical c15497 f15497 t15497 check15497
theorem check15520 : FifthStrict.CornerKernel.rawCheck f15520 t15520 c15520.box = true := check_of_batch batchCheckOK 14 rfl
theorem area15520 : StrictCut c15520 := physical c15520 f15520 t15520 check15520
theorem check15521 : FifthStrict.CornerKernel.rawCheck f15521 t15521 c15521.box = true := check_of_batch batchCheckOK 15 rfl
theorem area15521 : StrictCut c15521 := physical c15521 f15521 t15521 check15521
theorem check15522 : FifthStrict.CornerKernel.rawCheck f15522 t15522 c15522.box = true := check_of_batch batchCheckOK 16 rfl
theorem area15522 : StrictCut c15522 := physical c15522 f15522 t15522 check15522
theorem check15530 : FifthStrict.CornerKernel.rawCheck f15530 t15530 c15530.box = true := check_of_batch batchCheckOK 17 rfl
theorem area15530 : StrictCut c15530 := physical c15530 f15530 t15530 check15530
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15278
  · exact area15288
  · exact area15312
  · exact area15325
  · exact area15327
  · exact area15333
  · exact area15343
  · exact area15363
  · exact area15365
  · exact area15403
  · exact area15429
  · exact area15456
  · exact area15459
  · exact area15497
  · exact area15520
  · exact area15521
  · exact area15522
  · exact area15530
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0279
