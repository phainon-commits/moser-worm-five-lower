import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0023
def c28630 : Cut := ⟨28630,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f28630 : AnnotatedLeaf := [⟨⟨50727250318930088,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21330343718997847,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t28630 : CornerProof.Search := (.branch (2,3) .done .done)
def c28876 : Cut := ⟨28876,[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,0),(0,2152720621883097)]⟩
def f28876 : AnnotatedLeaf := [⟨⟨61451791150732801,[0, 6, 7, 12, 1, 8, 10]⟩,.terminal⟩,⟨⟨10605802887195134,[6, 7, 12, 1, 10, 0]⟩,(.rotate 4 .terminal)⟩]
def t28876 : CornerProof.Search := (.branch (2,0) .done .done)
def c28886 : Cut := ⟨28886,[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17029530446266333,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f28886 : AnnotatedLeaf := [⟨⟨29433928206481860,[0, 9, 2, 6, 10, 1, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42623665831446075,[0, 9, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28886 : CornerProof.Search := (.branch (1,0) .done .done)
def c28907 : Cut := ⟨28907,[(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28907 : AnnotatedLeaf := [⟨⟨45814343309240237,[0, 9, 2, 7, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26243250728687698,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t28907 : CornerProof.Search := (.branch (0,0) .done .done)
def c28908 : Cut := ⟨28908,[(70742377520284405,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28908 : AnnotatedLeaf := [⟨⟨45814343309240237,[0, 9, 2, 7, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26243250728687698,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t28908 : CornerProof.Search := (.branch (0,0) .done .done)
def c29007 : Cut := ⟨29007,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f29007 : AnnotatedLeaf := [⟨⟨47687414389442441,[2, 10, 1, 11, 7, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨24370179648485494,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t29007 : CornerProof.Search := (.branch (2,3) .done .done)
def c29105 : Cut := ⟨29105,[(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,0)]⟩
def f29105 : AnnotatedLeaf := [⟨⟨20190681964615,[2, 5, 10, 3, 4, 0, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨72037403355963320,[2, 5, 10, 3, 7, 0, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t29105 : CornerProof.Search := (.branch (2,1) .done .done)
def c29123 : Cut := ⟨29123,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f29123 : AnnotatedLeaf := [⟨⟨47677114765181036,[4, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24380479272746899,[2, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t29123 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c28630,c28876,c28886,c28907,c28908,c29007,c29105,c29123]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28630,t28630,c28630.box),(f28876,t28876,c28876.box),(f28886,t28886,c28886.box),(f28907,t28907,c28907.box),(f28908,t28908,c28908.box),(f29007,t29007,c29007.box),(f29105,t29105,c29105.box),(f29123,t29123,c29123.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28630 : FifthStrict.CornerKernel.rawCheck f28630 t28630 c28630.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28630 : StrictCut c28630 := physical c28630 f28630 t28630 check28630
theorem check28876 : FifthStrict.CornerKernel.rawCheck f28876 t28876 c28876.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28876 : StrictCut c28876 := physical c28876 f28876 t28876 check28876
theorem check28886 : FifthStrict.CornerKernel.rawCheck f28886 t28886 c28886.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28886 : StrictCut c28886 := physical c28886 f28886 t28886 check28886
theorem check28907 : FifthStrict.CornerKernel.rawCheck f28907 t28907 c28907.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28907 : StrictCut c28907 := physical c28907 f28907 t28907 check28907
theorem check28908 : FifthStrict.CornerKernel.rawCheck f28908 t28908 c28908.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28908 : StrictCut c28908 := physical c28908 f28908 t28908 check28908
theorem check29007 : FifthStrict.CornerKernel.rawCheck f29007 t29007 c29007.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29007 : StrictCut c29007 := physical c29007 f29007 t29007 check29007
theorem check29105 : FifthStrict.CornerKernel.rawCheck f29105 t29105 c29105.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29105 : StrictCut c29105 := physical c29105 f29105 t29105 check29105
theorem check29123 : FifthStrict.CornerKernel.rawCheck f29123 t29123 c29123.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29123 : StrictCut c29123 := physical c29123 f29123 t29123 check29123
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28630
  · exact area28876
  · exact area28886
  · exact area28907
  · exact area28908
  · exact area29007
  · exact area29105
  · exact area29123
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0023
