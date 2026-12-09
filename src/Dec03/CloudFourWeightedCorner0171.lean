import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0171
def c27401 : Cut := ⟨27401,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f27401 : AnnotatedLeaf := [⟨⟨9531067628645396,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15516291299257393,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23861544067180537,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6386745014124293,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16761946028720314,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27401 : CornerProof.Search := (.branch (1,3) .done .done)
def c27422 : Cut := ⟨27422,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f27422 : AnnotatedLeaf := [⟨⟨23146087722938514,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3200184756751525,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18702658276259915,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7279449534681244,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19729213747296735,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27422 : CornerProof.Search := (.branch (1,3) .done .done)
def c27434 : Cut := ⟨27434,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f27434 : AnnotatedLeaf := [⟨⟨979148203458514,[2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨20178248138533862,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21795004448020446,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨11447249749023108,[0, 9, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17657943498892003,[0, 9, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t27434 : CornerProof.Search := (.branch (1,0) .done .done)
def c27506 : Cut := ⟨27506,[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27506 : AnnotatedLeaf := [⟨⟨7527269572223652,[0, 8, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9149087854011988,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨36626794596577028,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4402124804394835,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14352317210720430,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27506 : CornerProof.Search := (.branch (2,0) .done .done)
def c27523 : Cut := ⟨27523,[(61310060517579817,66026219018932111),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27523 : AnnotatedLeaf := [⟨⟨8345200013419054,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9752089300846113,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25842458104025428,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18667946115599212,[0, 8, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9449900504038126,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27523 : CornerProof.Search := (.branch (2,0) .done .done)
def c27528 : Cut := ⟨27528,[(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13696984896466389,-12916323731298583),(-19037877553598949,-13598483966856393),(-16722578066031687,-12916323731298583),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f27528 : AnnotatedLeaf := [⟨⟨7499685428350045,[0, 9, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15482371828672410,[0, 9, 5, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3339749075418322,[0, 8, 5, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33922134097980439,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11813653607506717,[4, 5, 6, 10, 1, 11, 12, 0]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t27528 : CornerProof.Search := (.branch (1,0) .done .done)
def c27574 : Cut := ⟨27574,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11764947862083850,-9687242798473938),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f27574 : AnnotatedLeaf := [⟨⟨1953857298836322,[0, 8, 5, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8729752369594650,[0, 9, 5, 10, 3, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14318765840194402,[0, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21236256100849891,[0, 9, 5, 3, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25818962428452669,[0, 9, 8, 5, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t27574 : CornerProof.Search := (.branch (0,1) .done .done)
def c27575 : Cut := ⟨27575,[(62489100142917890,63668139768255964),(86659412462348393,91965090776369723),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def f27575 : AnnotatedLeaf := [⟨⟨11914749114905237,[0, 9, 2, 1, 11, 7]⟩,.terminal⟩,⟨⟨2734779600724921,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27498434929601292,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23461305109209311,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6448325283487173,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27575 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c27401,c27422,c27434,c27506,c27523,c27528,c27574,c27575]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27401,t27401,c27401.box),(f27422,t27422,c27422.box),(f27434,t27434,c27434.box),(f27506,t27506,c27506.box),(f27523,t27523,c27523.box),(f27528,t27528,c27528.box),(f27574,t27574,c27574.box),(f27575,t27575,c27575.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27401 : FifthStrict.CornerKernel.rawCheck f27401 t27401 c27401.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27401 : StrictCut c27401 := physical c27401 f27401 t27401 check27401
theorem check27422 : FifthStrict.CornerKernel.rawCheck f27422 t27422 c27422.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27422 : StrictCut c27422 := physical c27422 f27422 t27422 check27422
theorem check27434 : FifthStrict.CornerKernel.rawCheck f27434 t27434 c27434.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27434 : StrictCut c27434 := physical c27434 f27434 t27434 check27434
theorem check27506 : FifthStrict.CornerKernel.rawCheck f27506 t27506 c27506.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27506 : StrictCut c27506 := physical c27506 f27506 t27506 check27506
theorem check27523 : FifthStrict.CornerKernel.rawCheck f27523 t27523 c27523.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27523 : StrictCut c27523 := physical c27523 f27523 t27523 check27523
theorem check27528 : FifthStrict.CornerKernel.rawCheck f27528 t27528 c27528.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27528 : StrictCut c27528 := physical c27528 f27528 t27528 check27528
theorem check27574 : FifthStrict.CornerKernel.rawCheck f27574 t27574 c27574.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27574 : StrictCut c27574 := physical c27574 f27574 t27574 check27574
theorem check27575 : FifthStrict.CornerKernel.rawCheck f27575 t27575 c27575.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27575 : StrictCut c27575 := physical c27575 f27575 t27575 check27575
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27401
  · exact area27422
  · exact area27434
  · exact area27506
  · exact area27523
  · exact area27528
  · exact area27574
  · exact area27575
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0171
