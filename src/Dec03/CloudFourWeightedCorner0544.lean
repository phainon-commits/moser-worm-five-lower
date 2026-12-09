import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0544
def c26358 : Cut := ⟨26358,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26358 : AnnotatedLeaf := [⟨⟨3404615609801641,[0, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨982450530935678,[0, 2, 5, 1, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18707774725724578,[2, 5, 1, 6, 0, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48962753171466037,[0, 2, 1, 6, 4]⟩,.terminal⟩]
def t26358 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)
def c26367 : Cut := ⟨26367,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f26367 : AnnotatedLeaf := [⟨⟨5894631704480785,[9, 3, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6774273270489316,[9, 3, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22142181106629320,[9, 5, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨37246507956328513,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t26367 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (1,3) .done .done)))
def c26416 : Cut := ⟨26416,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f26416 : AnnotatedLeaf := [⟨⟨6172345202725067,[0, 9, 8, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12735803029102132,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7]⟩,(.rotate 9 .terminal)⟩,⟨⟨3829806503459589,[0, 9, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨49319639302641146,[0, 9, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t26416 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def c26420 : Cut := ⟨26420,[(0,4716158501352293),(152096111668611465,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]⟩
def f26420 : AnnotatedLeaf := [⟨⟨49116457279753302,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3928518129474552,[8, 3, 5, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2619012086316368,[8, 3, 4, 7, 0]⟩,.terminal⟩,⟨⟨16393606542383712,[8, 3, 5, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t26420 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)
def c26450 : Cut := ⟨26450,[(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f26450 : AnnotatedLeaf := [⟨⟨11745066223394996,[0, 9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31601835367052179,[0, 9, 8, 3, 11, 4]⟩,.terminal⟩,⟨⟨7362856768878041,[0, 9, 2, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21347835678602718,[0, 9, 2, 1, 4, 7]⟩,(.rotate 2 .terminal)⟩]
def t26450 : CornerProof.Search := (.branch (2,3) (.branch (0,0) (.branch (1,1) .done .done) .done) .done)
def c26471 : Cut := ⟨26471,[(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,7074237752028440),(14278408165199210,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f26471 : AnnotatedLeaf := [⟨⟨22029230827974868,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22005831493405338,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7258114794296089,[2, 8, 10, 1, 6, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20764416922251640,[2, 10, 1, 4, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t26471 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c26483 : Cut := ⟨26483,[(4716158501352293,9432317002704587),(113187804032455044,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]⟩
def f26483 : AnnotatedLeaf := [⟨⟨50758532826344962,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨1061171795097451,[0, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2606577035255649,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨17631312381229872,[0, 2, 3, 1, 4]⟩,.terminal⟩]
def t26483 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))
def c26501 : Cut := ⟨26501,[(61310060517579817,66026219018932111),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8567518227440364,-6458161865649292),(4079545190056917,5439393586742556),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26501 : AnnotatedLeaf := [⟨⟨13483039774872286,[0, 9, 7, 2, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20704225700742284,[0, 9, 7, 8, 10, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨386427438887650,[0, 7, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37483901123425714,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26501 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c26358,c26367,c26416,c26420,c26450,c26471,c26483,c26501]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26358,t26358,c26358.box),(f26367,t26367,c26367.box),(f26416,t26416,c26416.box),(f26420,t26420,c26420.box),(f26450,t26450,c26450.box),(f26471,t26471,c26471.box),(f26483,t26483,c26483.box),(f26501,t26501,c26501.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26358 : FifthStrict.CornerKernel.rawCheck f26358 t26358 c26358.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26358 : StrictCut c26358 := physical c26358 f26358 t26358 check26358
theorem check26367 : FifthStrict.CornerKernel.rawCheck f26367 t26367 c26367.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26367 : StrictCut c26367 := physical c26367 f26367 t26367 check26367
theorem check26416 : FifthStrict.CornerKernel.rawCheck f26416 t26416 c26416.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26416 : StrictCut c26416 := physical c26416 f26416 t26416 check26416
theorem check26420 : FifthStrict.CornerKernel.rawCheck f26420 t26420 c26420.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26420 : StrictCut c26420 := physical c26420 f26420 t26420 check26420
theorem check26450 : FifthStrict.CornerKernel.rawCheck f26450 t26450 c26450.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26450 : StrictCut c26450 := physical c26450 f26450 t26450 check26450
theorem check26471 : FifthStrict.CornerKernel.rawCheck f26471 t26471 c26471.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26471 : StrictCut c26471 := physical c26471 f26471 t26471 check26471
theorem check26483 : FifthStrict.CornerKernel.rawCheck f26483 t26483 c26483.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26483 : StrictCut c26483 := physical c26483 f26483 t26483 check26483
theorem check26501 : FifthStrict.CornerKernel.rawCheck f26501 t26501 c26501.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26501 : StrictCut c26501 := physical c26501 f26501 t26501 check26501
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26358
  · exact area26367
  · exact area26416
  · exact area26420
  · exact area26450
  · exact area26471
  · exact area26483
  · exact area26501
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0544
