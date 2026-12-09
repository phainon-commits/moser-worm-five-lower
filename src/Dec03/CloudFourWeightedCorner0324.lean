import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0324
def c13123 : Cut := ⟨13123,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f13123 : AnnotatedLeaf := [⟨⟨39270088288001034,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15701689044373132,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13259999314325936,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3825817391227831,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t13123 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c13148 : Cut := ⟨13148,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f13148 : AnnotatedLeaf := [⟨⟨11624637459088383,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26470819491356174,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨32299159722531541,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨1662977364951835,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13148 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c13213 : Cut := ⟨13213,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f13213 : AnnotatedLeaf := [⟨⟨525199340718011,[0, 9, 5, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨40275477929141095,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12046526325546069,[5, 1, 3, 4, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨19210390442522759,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t13213 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done .done))
def c13219 : Cut := ⟨13219,[(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f13219 : AnnotatedLeaf := [⟨⟨525199340718011,[0, 9, 5, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨40275477929141095,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12046526325546069,[5, 1, 3, 4, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨19210390442522759,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t13219 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done .done))
def c13259 : Cut := ⟨13259,[(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(997725299719838,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]⟩
def f13259 : AnnotatedLeaf := [⟨⟨17831183429729267,[4, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17780080616383133,[8, 1, 4, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨3954974219240765,[8, 1, 11, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32491355772574769,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t13259 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c13273 : Cut := ⟨13273,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7727813790293820,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6697680587655423),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f13273 : AnnotatedLeaf := [⟨⟨72508458403823,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24798728137795233,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46642948354889148,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨543409086839730,[0, 7, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t13273 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done .done))
def c13278 : Cut := ⟨13278,[(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f13278 : AnnotatedLeaf := [⟨⟨3387091992178059,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29044684871889710,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨20063672724897400,[8, 10, 1, 6, 12, 0, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨19562144448962764,[0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t13278 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c13309 : Cut := ⟨13309,[(61310060517579817,66026219018932111),(208247873825337209,208690013684838987),(4421398595017775,5305678314021330),(12238635570170752,13598483966856391),(-7328199667582041,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7398380881871221),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f13309 : AnnotatedLeaf := [⟨⟨5096112938128124,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9643293935121482,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15511008165061429,[0, 7, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨41807178999616899,[0, 2, 10, 1, 11, 3, 6, 4, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t13309 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c13123,c13148,c13213,c13219,c13259,c13273,c13278,c13309]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13123,t13123,c13123.box),(f13148,t13148,c13148.box),(f13213,t13213,c13213.box),(f13219,t13219,c13219.box),(f13259,t13259,c13259.box),(f13273,t13273,c13273.box),(f13278,t13278,c13278.box),(f13309,t13309,c13309.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13123 : FifthStrict.CornerKernel.rawCheck f13123 t13123 c13123.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13123 : StrictCut c13123 := physical c13123 f13123 t13123 check13123
theorem check13148 : FifthStrict.CornerKernel.rawCheck f13148 t13148 c13148.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13148 : StrictCut c13148 := physical c13148 f13148 t13148 check13148
theorem check13213 : FifthStrict.CornerKernel.rawCheck f13213 t13213 c13213.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13213 : StrictCut c13213 := physical c13213 f13213 t13213 check13213
theorem check13219 : FifthStrict.CornerKernel.rawCheck f13219 t13219 c13219.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13219 : StrictCut c13219 := physical c13219 f13219 t13219 check13219
theorem check13259 : FifthStrict.CornerKernel.rawCheck f13259 t13259 c13259.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13259 : StrictCut c13259 := physical c13259 f13259 t13259 check13259
theorem check13273 : FifthStrict.CornerKernel.rawCheck f13273 t13273 c13273.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13273 : StrictCut c13273 := physical c13273 f13273 t13273 check13273
theorem check13278 : FifthStrict.CornerKernel.rawCheck f13278 t13278 c13278.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13278 : StrictCut c13278 := physical c13278 f13278 t13278 check13278
theorem check13309 : FifthStrict.CornerKernel.rawCheck f13309 t13309 c13309.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13309 : StrictCut c13309 := physical c13309 f13309 t13309 check13309
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13123
  · exact area13148
  · exact area13213
  · exact area13219
  · exact area13259
  · exact area13273
  · exact area13278
  · exact area13309
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0324
