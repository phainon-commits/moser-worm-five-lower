import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0280
def c19398 : Cut := ⟨19398,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19398 : AnnotatedLeaf := [⟨⟨4001595626698493,[0, 6, 7, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27360592210971249,[0, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40695406200258193,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t19398 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c19402 : Cut := ⟨19402,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19402 : AnnotatedLeaf := [⟨⟨13786306192999110,[0, 9, 7, 10, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨26383227505022768,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31888060339906057,[0, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19402 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c19700 : Cut := ⟨19700,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f19700 : AnnotatedLeaf := [⟨⟨30068332559821408,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27576943119457495,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14412318358649032,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t19700 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c19730 : Cut := ⟨19730,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f19730 : AnnotatedLeaf := [⟨⟨16746998240535952,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨21032924198166448,[0, 6, 2, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨34277671599225534,[0, 6, 2, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t19730 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c19801 : Cut := ⟨19801,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(0,8159090380113834),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4640307294779252),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19801 : AnnotatedLeaf := [⟨⟨28260754366870655,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨228179306890938,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨43568660364166341,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19801 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done .done) .done)
def c19845 : Cut := ⟨19845,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-6458161865649292,-2152720621883098),(0,5439393586742556),(-2152720621883098,0)]⟩
def f19845 : AnnotatedLeaf := [⟨⟨17864138033613791,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨32677303636581373,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨21516152367732770,[0, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19845 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c19915 : Cut := ⟨19915,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19915 : AnnotatedLeaf := [⟨⟨1598729372955738,[0, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37099724835833403,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨33359139829138794,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19915 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def c19980 : Cut := ⟨19980,[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19980 : AnnotatedLeaf := [⟨⟨38694970839273131,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8885617854300700,[0, 5, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24477005344354104,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19980 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def cuts : List Cut := [c19398,c19402,c19700,c19730,c19801,c19845,c19915,c19980]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19398,t19398,c19398.box),(f19402,t19402,c19402.box),(f19700,t19700,c19700.box),(f19730,t19730,c19730.box),(f19801,t19801,c19801.box),(f19845,t19845,c19845.box),(f19915,t19915,c19915.box),(f19980,t19980,c19980.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19398 : FifthStrict.CornerKernel.rawCheck f19398 t19398 c19398.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19398 : StrictCut c19398 := physical c19398 f19398 t19398 check19398
theorem check19402 : FifthStrict.CornerKernel.rawCheck f19402 t19402 c19402.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19402 : StrictCut c19402 := physical c19402 f19402 t19402 check19402
theorem check19700 : FifthStrict.CornerKernel.rawCheck f19700 t19700 c19700.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19700 : StrictCut c19700 := physical c19700 f19700 t19700 check19700
theorem check19730 : FifthStrict.CornerKernel.rawCheck f19730 t19730 c19730.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19730 : StrictCut c19730 := physical c19730 f19730 t19730 check19730
theorem check19801 : FifthStrict.CornerKernel.rawCheck f19801 t19801 c19801.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19801 : StrictCut c19801 := physical c19801 f19801 t19801 check19801
theorem check19845 : FifthStrict.CornerKernel.rawCheck f19845 t19845 c19845.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19845 : StrictCut c19845 := physical c19845 f19845 t19845 check19845
theorem check19915 : FifthStrict.CornerKernel.rawCheck f19915 t19915 c19915.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19915 : StrictCut c19915 := physical c19915 f19915 t19915 check19915
theorem check19980 : FifthStrict.CornerKernel.rawCheck f19980 t19980 c19980.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19980 : StrictCut c19980 := physical c19980 f19980 t19980 check19980
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19398
  · exact area19402
  · exact area19700
  · exact area19730
  · exact area19801
  · exact area19845
  · exact area19915
  · exact area19980
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0280
