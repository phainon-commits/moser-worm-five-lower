import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0807
def c34120 : Cut := ⟨34120,[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f34120 : AnnotatedLeaf := [⟨⟨30966084937400243,[0, 8, 2, 5, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨41091509100527692,[0, 8, 2, 5, 10, 11, 3, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t34120 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (0,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))
def c34200 : Cut := ⟨34200,[(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f34200 : AnnotatedLeaf := [⟨⟨44315781630102186,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27741812407825749,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t34200 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)) .done)
def c34261 : Cut := ⟨34261,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f34261 : AnnotatedLeaf := [⟨⟨32393955450656107,[0, 8, 1, 11, 4]⟩,.terminal⟩,⟨⟨39663638587271828,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩]
def t34261 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))
def c34396 : Cut := ⟨34396,[(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7265432098855452,7534522176590839),(8159090380113834,9518938776799473),(6645388391662099,8610882487532388),(0,1359848396685639),(2152720621883097,2690900777353871)]⟩
def f34396 : AnnotatedLeaf := [⟨⟨38396028630727146,[4, 12, 0, 9, 8, 3, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨33661565407200789,[0, 9, 8, 2, 3, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34396 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) (.branch (2,3) (.branch (1,3) (.branch (1,0) .done .done) .done) .done) .done))
def c34490 : Cut := ⟨34490,[(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,6996342021120065)]⟩
def f34490 : AnnotatedLeaf := [⟨⟨30393396111914329,[4, 2, 12, 1, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨41664197926013606,[4, 2, 5, 12, 1, 9, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34490 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (0,3) (.branch (2,0) (.branch (1,1) .done .done) .done) .done) .done))
def c34664 : Cut := ⟨34664,[(60131020892241743,61310060517579817),(336026293221350912,336468433080852689),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-4439986282633889,-4305441243766195),(-2719696793371279,-1359848396685640),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-2152720621883098,0)]⟩
def f34664 : AnnotatedLeaf := [⟨⟨16336794894092329,[0, 6, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨55720799143835606,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t34664 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done) .done)
def c34741 : Cut := ⟨34741,[(63668139768255964,66026219018932111),(337352712799856244,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5516346593575438,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]⟩
def f34741 : AnnotatedLeaf := [⟨⟨31258167656644411,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨40799426381283524,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t34741 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done))
def c2705 : Cut := ⟨2705,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f2705 : AnnotatedLeaf := [⟨⟨3818461327327154,[2, 7, 1, 8, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2918756188050186,[2, 1, 3, 5, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨65320376522550594,[2, 7, 1, 5, 4, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t2705 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done))))
def cuts : List Cut := [c34120,c34200,c34261,c34396,c34490,c34664,c34741,c2705]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34120,t34120,c34120.box),(f34200,t34200,c34200.box),(f34261,t34261,c34261.box),(f34396,t34396,c34396.box),(f34490,t34490,c34490.box),(f34664,t34664,c34664.box),(f34741,t34741,c34741.box),(f2705,t2705,c2705.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34120 : FifthStrict.CornerKernel.rawCheck f34120 t34120 c34120.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34120 : StrictCut c34120 := physical c34120 f34120 t34120 check34120
theorem check34200 : FifthStrict.CornerKernel.rawCheck f34200 t34200 c34200.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34200 : StrictCut c34200 := physical c34200 f34200 t34200 check34200
theorem check34261 : FifthStrict.CornerKernel.rawCheck f34261 t34261 c34261.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34261 : StrictCut c34261 := physical c34261 f34261 t34261 check34261
theorem check34396 : FifthStrict.CornerKernel.rawCheck f34396 t34396 c34396.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34396 : StrictCut c34396 := physical c34396 f34396 t34396 check34396
theorem check34490 : FifthStrict.CornerKernel.rawCheck f34490 t34490 c34490.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34490 : StrictCut c34490 := physical c34490 f34490 t34490 check34490
theorem check34664 : FifthStrict.CornerKernel.rawCheck f34664 t34664 c34664.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34664 : StrictCut c34664 := physical c34664 f34664 t34664 check34664
theorem check34741 : FifthStrict.CornerKernel.rawCheck f34741 t34741 c34741.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34741 : StrictCut c34741 := physical c34741 f34741 t34741 check34741
theorem check2705 : FifthStrict.CornerKernel.rawCheck f2705 t2705 c2705.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2705 : StrictCut c2705 := physical c2705 f2705 t2705 check2705
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34120
  · exact area34200
  · exact area34261
  · exact area34396
  · exact area34490
  · exact area34664
  · exact area34741
  · exact area2705
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0807
