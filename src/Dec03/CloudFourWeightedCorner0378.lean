import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0378
def c10720 : Cut := ⟨10720,[(60131020892241743,60720540704910780),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f10720 : AnnotatedLeaf := [⟨⟨25118924415583674,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21103890912288236,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8914054005807864,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8688230261894204,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8232494442353955,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t10720 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c10870 : Cut := ⟨10870,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10870 : AnnotatedLeaf := [⟨⟨22543795453550203,[0, 9, 7, 8, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3868237264449976,[0, 6, 7, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19458469135686173,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1358608103989653,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24828484080251929,[0, 6, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t10870 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c10925 : Cut := ⟨10925,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-7534522176590841,-6996342021120067),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10925 : AnnotatedLeaf := [⟨⟨19264587389746492,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4721246059339949,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19434784184272346,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21889348014742424,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6747628389826723,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t10925 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c10969 : Cut := ⟨10969,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10969 : AnnotatedLeaf := [⟨⟨18911618472410091,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17404239392212616,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18900880810023791,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5702854386819367,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨11138000976462068,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t10969 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c11115 : Cut := ⟨11115,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11115 : AnnotatedLeaf := [⟨⟨2938241495308008,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23277980862201627,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3708248440794148,[0, 9, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20976100444199267,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21157022795424884,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11115 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c11126 : Cut := ⟨11126,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11126 : AnnotatedLeaf := [⟨⟨2938241495308008,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23277980862201627,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3708248440794148,[0, 9, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20976100444199267,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21157022795424884,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11126 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c11179 : Cut := ⟨11179,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f11179 : AnnotatedLeaf := [⟨⟨11199827750102896,[2, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17161381936240091,[2, 10, 1, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13358379416610731,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16258486159656423,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14079518775317793,[0, 8, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t11179 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c11254 : Cut := ⟨11254,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f11254 : AnnotatedLeaf := [⟨⟨13963940556208777,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨612064913920721,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨34398398621658936,[9, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨13734306839067956,[2, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9348883107071543,[5, 9, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11254 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c10720,c10870,c10925,c10969,c11115,c11126,c11179,c11254]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10720,t10720,c10720.box),(f10870,t10870,c10870.box),(f10925,t10925,c10925.box),(f10969,t10969,c10969.box),(f11115,t11115,c11115.box),(f11126,t11126,c11126.box),(f11179,t11179,c11179.box),(f11254,t11254,c11254.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10720 : FifthStrict.CornerKernel.rawCheck f10720 t10720 c10720.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10720 : StrictCut c10720 := physical c10720 f10720 t10720 check10720
theorem check10870 : FifthStrict.CornerKernel.rawCheck f10870 t10870 c10870.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10870 : StrictCut c10870 := physical c10870 f10870 t10870 check10870
theorem check10925 : FifthStrict.CornerKernel.rawCheck f10925 t10925 c10925.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10925 : StrictCut c10925 := physical c10925 f10925 t10925 check10925
theorem check10969 : FifthStrict.CornerKernel.rawCheck f10969 t10969 c10969.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10969 : StrictCut c10969 := physical c10969 f10969 t10969 check10969
theorem check11115 : FifthStrict.CornerKernel.rawCheck f11115 t11115 c11115.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11115 : StrictCut c11115 := physical c11115 f11115 t11115 check11115
theorem check11126 : FifthStrict.CornerKernel.rawCheck f11126 t11126 c11126.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11126 : StrictCut c11126 := physical c11126 f11126 t11126 check11126
theorem check11179 : FifthStrict.CornerKernel.rawCheck f11179 t11179 c11179.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11179 : StrictCut c11179 := physical c11179 f11179 t11179 check11179
theorem check11254 : FifthStrict.CornerKernel.rawCheck f11254 t11254 c11254.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11254 : StrictCut c11254 := physical c11254 f11254 t11254 check11254
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10720
  · exact area10870
  · exact area10925
  · exact area10969
  · exact area11115
  · exact area11126
  · exact area11179
  · exact area11254
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0378
