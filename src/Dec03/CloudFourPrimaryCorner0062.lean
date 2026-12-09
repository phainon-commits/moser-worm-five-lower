import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0062
def c34924 : Cut := ⟨34924,[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,15830383995084156),(-12916323731298583,-9810469210614137),(0,2719696793371278),(-4305441243766195,-3229080932824647)]⟩
def f34924 : AnnotatedLeaf := [⟨⟨1064200832795136,[0, 2, 7, 3, 1, 5, 10]⟩,.terminal⟩,⟨⟨68589163606387456,[0, 2, 1, 10]⟩,.terminal⟩,⟨⟨2404229598745344,[0, 2, 7, 3, 1, 10]⟩,.terminal⟩]
def t34924 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) .done .done))
def c35145 : Cut := ⟨35145,[(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-8610882487532389,-6583307892094662),(5439393586742556,5609374636328260),(-3229080932824647,-2152720621883098)]⟩
def f35145 : AnnotatedLeaf := [⟨⟨35790872676239872,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨15454257463524096,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨20812463898163968,[2, 10, 3, 8, 4, 5, 0]⟩,.terminal⟩]
def t35145 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done .done) .done)
def c517 : Cut := ⟨517,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(992772781281611,4305441243766194),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]⟩
def f517 : AnnotatedLeaf := [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩]
def t517 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c757 : Cut := ⟨757,[(68384298269608258,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4720060639860431),(5439393586742556,10878787173485113),(-12370787936628417,-8610882487532389),(5439393586742556,6799241983428195),(0,538180155470774)]⟩
def f757 : AnnotatedLeaf := [⟨⟨51267886346939904,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18998780121101824,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1543980985728768,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨246946584157440,[0, 2, 1, 11, 4]⟩,.terminal⟩]
def t757 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c817 : Cut := ⟨817,[(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(12916323731298582,15882563060654840),(0,2719696793371278),(0,4305441243766194)]⟩
def f817 : AnnotatedLeaf := [⟨⟨49920284043092992,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨22101194333587200,[8, 1, 3, 6, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨256,[0, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36115661247488,[0, 2, 1, 6, 4]⟩,.terminal⟩]
def t817 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c2408 : Cut := ⟨2408,[(0,4716158501352293),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(2192645573011691,8610882487532388)]⟩
def f2408 : AnnotatedLeaf := [⟨⟨24217486918099456,[0, 2, 12, 1, 9, 4, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2919600622479360,[0, 2, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4413490983191552,[12, 1, 4, 10, 11, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40507015514157568,[11, 2, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t2408 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done .done) .done)
def c3713 : Cut := ⟨3713,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3713 : AnnotatedLeaf := [⟨⟨7019658924390656,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨12751842827261184,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨28466973949498112,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨23819118336777984,[6, 2, 1, 5, 12, 0]⟩,.terminal⟩]
def t3713 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done .done))
def c3735 : Cut := ⟨3735,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3735 : AnnotatedLeaf := [⟨⟨13174265042318592,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29401386772465664,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨22223645506270720,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨7258296716872960,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩]
def t3735 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c34924,c35145,c517,c757,c817,c2408,c3713,c3735]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34924,t34924,c34924.box),(f35145,t35145,c35145.box),(f517,t517,c517.box),(f757,t757,c757.box),(f817,t817,c817.box),(f2408,t2408,c2408.box),(f3713,t3713,c3713.box),(f3735,t3735,c3735.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34924 : FifthStrict.CornerKernel.rawCheck f34924 t34924 c34924.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34924 : StrictCut c34924 := physical c34924 f34924 t34924 check34924
theorem check35145 : FifthStrict.CornerKernel.rawCheck f35145 t35145 c35145.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35145 : StrictCut c35145 := physical c35145 f35145 t35145 check35145
theorem check517 : FifthStrict.CornerKernel.rawCheck f517 t517 c517.box = true := check_of_batch batchCheckOK 2 rfl
theorem area517 : StrictCut c517 := physical c517 f517 t517 check517
theorem check757 : FifthStrict.CornerKernel.rawCheck f757 t757 c757.box = true := check_of_batch batchCheckOK 3 rfl
theorem area757 : StrictCut c757 := physical c757 f757 t757 check757
theorem check817 : FifthStrict.CornerKernel.rawCheck f817 t817 c817.box = true := check_of_batch batchCheckOK 4 rfl
theorem area817 : StrictCut c817 := physical c817 f817 t817 check817
theorem check2408 : FifthStrict.CornerKernel.rawCheck f2408 t2408 c2408.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2408 : StrictCut c2408 := physical c2408 f2408 t2408 check2408
theorem check3713 : FifthStrict.CornerKernel.rawCheck f3713 t3713 c3713.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3713 : StrictCut c3713 := physical c3713 f3713 t3713 check3713
theorem check3735 : FifthStrict.CornerKernel.rawCheck f3735 t3735 c3735.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3735 : StrictCut c3735 := physical c3735 f3735 t3735 check3735
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34924
  · exact area35145
  · exact area517
  · exact area757
  · exact area817
  · exact area2408
  · exact area3713
  · exact area3735
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0062
