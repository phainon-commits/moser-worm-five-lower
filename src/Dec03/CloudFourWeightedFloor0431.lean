import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0431
def c5921 : Cut := ⟨5921,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f5921 : AnnotatedLeaf := [⟨⟨9926291190637492,[9, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨24389615070417383,[9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨25738687937112720,[4, 7, 0, 9, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12002999839760339,[4, 7, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5921 : CornerProof.Search := .done
def c5925 : Cut := ⟨5925,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f5925 : AnnotatedLeaf := [⟨⟨12108411248756761,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23690947689434198,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22449459259246612,[7, 0, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13808775840490363,[7, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5925 : CornerProof.Search := .done
def c5932 : Cut := ⟨5932,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f5932 : AnnotatedLeaf := [⟨⟨16447908857020319,[7, 0, 9, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨1184483667544181,[7, 0, 9, 3, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨22799253193786132,[9, 8, 5, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31625948319577302,[0, 9, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩]
def t5932 : CornerProof.Search := .done
def c5940 : Cut := ⟨5940,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12279205616909972,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5940 : AnnotatedLeaf := [⟨⟨11154485509054530,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4525733414415938,[2, 7, 10, 1, 12, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17498019955548137,[9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38879355158909329,[2, 7, 1, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t5940 : CornerProof.Search := .done
def c5944 : Cut := ⟨5944,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5944 : AnnotatedLeaf := [⟨⟨18099538231775091,[2, 1, 11, 8, 12, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5732000813213726,[2, 7, 1, 11, 4, 0, 6]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17146686582569590,[2, 7, 1, 4, 9]⟩,.terminal⟩,⟨⟨31079368410369527,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t5944 : CornerProof.Search := .done
def c5945 : Cut := ⟨5945,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5945 : AnnotatedLeaf := [⟨⟨18099538231775091,[2, 1, 11, 8, 12, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5732000813213726,[2, 7, 1, 11, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17146686582569590,[2, 7, 1, 4, 9]⟩,.terminal⟩,⟨⟨31079368410369527,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t5945 : CornerProof.Search := .done
def c5946 : Cut := ⟨5946,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12895780111238370,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5946 : AnnotatedLeaf := [⟨⟨18099538231775091,[2, 1, 11, 8, 12, 9, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5732000813213726,[2, 7, 1, 11, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17146686582569590,[2, 7, 1, 4, 9]⟩,.terminal⟩,⟨⟨31079368410369527,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t5946 : CornerProof.Search := .done
def c5951 : Cut := ⟨5951,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5951 : AnnotatedLeaf := [⟨⟨15770880347137109,[2, 7, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12175128078039785,[4, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17922251834687034,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26189333778064006,[2, 7, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t5951 : CornerProof.Search := .done
def c5952 : Cut := ⟨5952,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5952 : AnnotatedLeaf := [⟨⟨18099538231775091,[2, 1, 11, 8, 12, 9, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5732000813213726,[2, 7, 1, 11, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17146686582569590,[2, 7, 1, 4, 9]⟩,.terminal⟩,⟨⟨31079368410369527,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t5952 : CornerProof.Search := .done
def c5957 : Cut := ⟨5957,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9498078643757449),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5957 : AnnotatedLeaf := [⟨⟨22449870419878192,[2, 1, 11, 8, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18039207867051648,[2, 7, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22049810693004882,[2, 7, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9518705057993212,[2, 10, 1, 8, 12, 9]⟩,(.rotate 5 .terminal)⟩]
def t5957 : CornerProof.Search := .done
def c5960 : Cut := ⟨5960,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9414621538342721),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5960 : AnnotatedLeaf := [⟨⟨50799783111542885,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12491002425886428,[9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7483727993403697,[9, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨1283080507094923,[2, 7, 10, 1, 4, 0, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩]
def t5960 : CornerProof.Search := .done
def c5961 : Cut := ⟨5961,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9533045311840294),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5961 : AnnotatedLeaf := [⟨⟨1178052456396755,[9, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨979083496718151,[2, 7, 10, 1, 8, 12, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨1762335853750813,[2, 7, 1, 12, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨68138122231062215,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t5961 : CornerProof.Search := .done
def c5963 : Cut := ⟨5963,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9533045311840294),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5963 : AnnotatedLeaf := [⟨⟨50799783111542885,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12491002425886428,[9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7483727993403697,[9, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨1283080507094923,[2, 7, 10, 1, 4, 0, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩]
def t5963 : CornerProof.Search := .done
def c5964 : Cut := ⟨5964,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-12378143575827809),(-19037877553598949,-16318180760227671),(-12616935957286039,-9068354534800981),(-5439393586742557,-2719696793371279),(-2152720621883098,-521736612511319)]⟩
def f5964 : AnnotatedLeaf := [⟨⟨21896756400100651,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26228611363767764,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5982226645175547,[2, 10, 1, 5, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨17949999628883971,[2, 7, 1, 11, 8, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t5964 : CornerProof.Search := .done
def c5969 : Cut := ⟨5969,[(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f5969 : AnnotatedLeaf := [⟨⟨15634246194108517,[0, 6, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4923774452716049,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33231535591104354,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18268037799999014,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t5969 : CornerProof.Search := .done
def c5970 : Cut := ⟨5970,[(58951981266903670,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f5970 : AnnotatedLeaf := [⟨⟨15634246194108517,[0, 6, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4923774452716049,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33231535591104354,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18268037799999014,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t5970 : CornerProof.Search := .done
def c6006 : Cut := ⟨6006,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12822790812509531,-11839963420357035),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f6006 : AnnotatedLeaf := [⟨⟨426799723560032,[0, 9, 7, 10, 3, 4]⟩,.terminal⟩,⟨⟨3414903488675218,[0, 9, 7, 1, 4]⟩,.terminal⟩,⟨⟨63343343922941823,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4872546902750861,[0, 9, 2, 10, 1, 5]⟩,.terminal⟩]
def t6006 : CornerProof.Search := .done
def c6023 : Cut := ⟨6023,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12785176027845793,-11839963420357035),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f6023 : AnnotatedLeaf := [⟨⟨426799723560032,[0, 9, 7, 10, 3, 4]⟩,.terminal⟩,⟨⟨3414903488675218,[0, 9, 7, 1, 4]⟩,.terminal⟩,⟨⟨63343343922941823,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4872546902750861,[0, 9, 2, 10, 1, 5]⟩,.terminal⟩]
def t6023 : CornerProof.Search := .done
def cuts : List Cut := [c5921,c5925,c5932,c5940,c5944,c5945,c5946,c5951,c5952,c5957,c5960,c5961,c5963,c5964,c5969,c5970,c6006,c6023]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5921,t5921,c5921.box),(f5925,t5925,c5925.box),(f5932,t5932,c5932.box),(f5940,t5940,c5940.box),(f5944,t5944,c5944.box),(f5945,t5945,c5945.box),(f5946,t5946,c5946.box),(f5951,t5951,c5951.box),(f5952,t5952,c5952.box),(f5957,t5957,c5957.box),(f5960,t5960,c5960.box),(f5961,t5961,c5961.box),(f5963,t5963,c5963.box),(f5964,t5964,c5964.box),(f5969,t5969,c5969.box),(f5970,t5970,c5970.box),(f6006,t6006,c6006.box),(f6023,t6023,c6023.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5921 : FifthStrict.CornerKernel.rawCheck f5921 t5921 c5921.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5921 : StrictCut c5921 := physical c5921 f5921 t5921 check5921
theorem check5925 : FifthStrict.CornerKernel.rawCheck f5925 t5925 c5925.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5925 : StrictCut c5925 := physical c5925 f5925 t5925 check5925
theorem check5932 : FifthStrict.CornerKernel.rawCheck f5932 t5932 c5932.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5932 : StrictCut c5932 := physical c5932 f5932 t5932 check5932
theorem check5940 : FifthStrict.CornerKernel.rawCheck f5940 t5940 c5940.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5940 : StrictCut c5940 := physical c5940 f5940 t5940 check5940
theorem check5944 : FifthStrict.CornerKernel.rawCheck f5944 t5944 c5944.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5944 : StrictCut c5944 := physical c5944 f5944 t5944 check5944
theorem check5945 : FifthStrict.CornerKernel.rawCheck f5945 t5945 c5945.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5945 : StrictCut c5945 := physical c5945 f5945 t5945 check5945
theorem check5946 : FifthStrict.CornerKernel.rawCheck f5946 t5946 c5946.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5946 : StrictCut c5946 := physical c5946 f5946 t5946 check5946
theorem check5951 : FifthStrict.CornerKernel.rawCheck f5951 t5951 c5951.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5951 : StrictCut c5951 := physical c5951 f5951 t5951 check5951
theorem check5952 : FifthStrict.CornerKernel.rawCheck f5952 t5952 c5952.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5952 : StrictCut c5952 := physical c5952 f5952 t5952 check5952
theorem check5957 : FifthStrict.CornerKernel.rawCheck f5957 t5957 c5957.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5957 : StrictCut c5957 := physical c5957 f5957 t5957 check5957
theorem check5960 : FifthStrict.CornerKernel.rawCheck f5960 t5960 c5960.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5960 : StrictCut c5960 := physical c5960 f5960 t5960 check5960
theorem check5961 : FifthStrict.CornerKernel.rawCheck f5961 t5961 c5961.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5961 : StrictCut c5961 := physical c5961 f5961 t5961 check5961
theorem check5963 : FifthStrict.CornerKernel.rawCheck f5963 t5963 c5963.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5963 : StrictCut c5963 := physical c5963 f5963 t5963 check5963
theorem check5964 : FifthStrict.CornerKernel.rawCheck f5964 t5964 c5964.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5964 : StrictCut c5964 := physical c5964 f5964 t5964 check5964
theorem check5969 : FifthStrict.CornerKernel.rawCheck f5969 t5969 c5969.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5969 : StrictCut c5969 := physical c5969 f5969 t5969 check5969
theorem check5970 : FifthStrict.CornerKernel.rawCheck f5970 t5970 c5970.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5970 : StrictCut c5970 := physical c5970 f5970 t5970 check5970
theorem check6006 : FifthStrict.CornerKernel.rawCheck f6006 t6006 c6006.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6006 : StrictCut c6006 := physical c6006 f6006 t6006 check6006
theorem check6023 : FifthStrict.CornerKernel.rawCheck f6023 t6023 c6023.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6023 : StrictCut c6023 := physical c6023 f6023 t6023 check6023
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5921
  · exact area5925
  · exact area5932
  · exact area5940
  · exact area5944
  · exact area5945
  · exact area5946
  · exact area5951
  · exact area5952
  · exact area5957
  · exact area5960
  · exact area5961
  · exact area5963
  · exact area5964
  · exact area5969
  · exact area5970
  · exact area6006
  · exact area6023
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0431
