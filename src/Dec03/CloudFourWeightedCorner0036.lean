import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0036
def c3935 : Cut := ⟨3935,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3935 : AnnotatedLeaf := [⟨⟨24042613319978854,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39551517403294376,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8463463314654705,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3935 : CornerProof.Search := (.branch (2,1) .done .done)
def c3957 : Cut := ⟨3957,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3957 : AnnotatedLeaf := [⟨⟨14403272810350990,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22651344655135993,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35002976572440952,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t3957 : CornerProof.Search := (.branch (2,0) .done .done)
def c3988 : Cut := ⟨3988,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f3988 : AnnotatedLeaf := [⟨⟨8224557082197895,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨24288425047845100,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39544611907884939,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t3988 : CornerProof.Search := (.branch (2,0) .done .done)
def c3999 : Cut := ⟨3999,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f3999 : AnnotatedLeaf := [⟨⟨3159828973268178,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨35702256934711615,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨33195508129948141,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t3999 : CornerProof.Search := (.branch (1,3) .done .done)
def c4010 : Cut := ⟨4010,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4010 : AnnotatedLeaf := [⟨⟨16915150544946168,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨34316168440897891,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20826275052083875,[0, 9, 5, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t4010 : CornerProof.Search := (.branch (2,0) .done .done)
def c4038 : Cut := ⟨4038,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f4038 : AnnotatedLeaf := [⟨⟨32099070483637399,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24756661130568673,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15201862423721863,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t4038 : CornerProof.Search := (.branch (2,1) .done .done)
def c4203 : Cut := ⟨4203,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4203 : AnnotatedLeaf := [⟨⟨27968159361929718,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6086407370520396,[2, 7, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38003027305477821,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t4203 : CornerProof.Search := (.branch (2,1) .done .done)
def c4310 : Cut := ⟨4310,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8839014578456656,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4310 : AnnotatedLeaf := [⟨⟨10404971815370371,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25453504325890808,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36199117896666755,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t4310 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c3935,c3957,c3988,c3999,c4010,c4038,c4203,c4310]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3935,t3935,c3935.box),(f3957,t3957,c3957.box),(f3988,t3988,c3988.box),(f3999,t3999,c3999.box),(f4010,t4010,c4010.box),(f4038,t4038,c4038.box),(f4203,t4203,c4203.box),(f4310,t4310,c4310.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3935 : FifthStrict.CornerKernel.rawCheck f3935 t3935 c3935.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3935 : StrictCut c3935 := physical c3935 f3935 t3935 check3935
theorem check3957 : FifthStrict.CornerKernel.rawCheck f3957 t3957 c3957.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3957 : StrictCut c3957 := physical c3957 f3957 t3957 check3957
theorem check3988 : FifthStrict.CornerKernel.rawCheck f3988 t3988 c3988.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3988 : StrictCut c3988 := physical c3988 f3988 t3988 check3988
theorem check3999 : FifthStrict.CornerKernel.rawCheck f3999 t3999 c3999.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3999 : StrictCut c3999 := physical c3999 f3999 t3999 check3999
theorem check4010 : FifthStrict.CornerKernel.rawCheck f4010 t4010 c4010.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4010 : StrictCut c4010 := physical c4010 f4010 t4010 check4010
theorem check4038 : FifthStrict.CornerKernel.rawCheck f4038 t4038 c4038.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4038 : StrictCut c4038 := physical c4038 f4038 t4038 check4038
theorem check4203 : FifthStrict.CornerKernel.rawCheck f4203 t4203 c4203.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4203 : StrictCut c4203 := physical c4203 f4203 t4203 check4203
theorem check4310 : FifthStrict.CornerKernel.rawCheck f4310 t4310 c4310.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4310 : StrictCut c4310 := physical c4310 f4310 t4310 check4310
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3935
  · exact area3957
  · exact area3988
  · exact area3999
  · exact area4010
  · exact area4038
  · exact area4203
  · exact area4310
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0036
