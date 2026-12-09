import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0065
def c27556 : Cut := ⟨27556,[(58951981266903670,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27556 : AnnotatedLeaf := [⟨⟨4445557091257756,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2322954742242662,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨65289082204427516,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t27556 : CornerProof.Search := (.branch (2,1) .done .done)
def c27600 : Cut := ⟨27600,[(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(3537118876014220,10611356628042660),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27600 : AnnotatedLeaf := [⟨⟨9694764890715556,[2, 10, 11, 7, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨18994406648267747,[2, 10, 3, 1, 7, 0, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨43368422498944632,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t27600 : CornerProof.Search := (.branch (2,0) .done .done)
def c27634 : Cut := ⟨27634,[(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27634 : AnnotatedLeaf := [⟨⟨9096982080163527,[0, 9, 2, 10, 1, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6975069898784128,[0, 9, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨55985542058980279,[0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t27634 : CornerProof.Search := (.branch (1,0) .done .done)
def c27690 : Cut := ⟨27690,[(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27690 : AnnotatedLeaf := [⟨⟨21279154076250897,[8, 5, 1, 11, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3126555442472442,[8, 5, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47651884519204596,[4, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t27690 : CornerProof.Search := (.branch (1,0) .done .done)
def c27698 : Cut := ⟨27698,[(61310060517579817,66026219018932111),(141484755040568805,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f27698 : AnnotatedLeaf := [⟨⟨13448681633171092,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21817098531331573,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36791813873425270,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t27698 : CornerProof.Search := (.branch (1,0) .done .done)
def c27725 : Cut := ⟨27725,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f27725 : AnnotatedLeaf := [⟨⟨43693572231920023,[4, 7, 2, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨24061108991158915,[2, 0, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4302912814848997,[7, 2, 8, 5, 10, 1, 4]⟩,.terminal⟩]
def t27725 : CornerProof.Search := (.branch (2,0) .done .done)
def c27738 : Cut := ⟨27738,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,10611356628042660),(-19037877553598949,-18357953355256130),(9687242798473936,10225422953944710),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,6458161865649291)]⟩
def f27738 : AnnotatedLeaf := [⟨⟨15591823350848351,[4, 7, 0, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10136195548457019,[4, 7, 12, 0, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨46329575138622564,[2, 8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t27738 : CornerProof.Search := (.branch (2,3) .done .done)
def c27762 : Cut := ⟨27762,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,21222713256085320),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27762 : AnnotatedLeaf := [⟨⟨12743139369609461,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨19762733662769220,[4, 7, 0, 2, 8, 3, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨39551721005549254,[4, 0, 2, 8, 5, 1, 6]⟩,.terminal⟩]
def t27762 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c27556,c27600,c27634,c27690,c27698,c27725,c27738,c27762]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27556,t27556,c27556.box),(f27600,t27600,c27600.box),(f27634,t27634,c27634.box),(f27690,t27690,c27690.box),(f27698,t27698,c27698.box),(f27725,t27725,c27725.box),(f27738,t27738,c27738.box),(f27762,t27762,c27762.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27556 : FifthStrict.CornerKernel.rawCheck f27556 t27556 c27556.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27556 : StrictCut c27556 := physical c27556 f27556 t27556 check27556
theorem check27600 : FifthStrict.CornerKernel.rawCheck f27600 t27600 c27600.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27600 : StrictCut c27600 := physical c27600 f27600 t27600 check27600
theorem check27634 : FifthStrict.CornerKernel.rawCheck f27634 t27634 c27634.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27634 : StrictCut c27634 := physical c27634 f27634 t27634 check27634
theorem check27690 : FifthStrict.CornerKernel.rawCheck f27690 t27690 c27690.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27690 : StrictCut c27690 := physical c27690 f27690 t27690 check27690
theorem check27698 : FifthStrict.CornerKernel.rawCheck f27698 t27698 c27698.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27698 : StrictCut c27698 := physical c27698 f27698 t27698 check27698
theorem check27725 : FifthStrict.CornerKernel.rawCheck f27725 t27725 c27725.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27725 : StrictCut c27725 := physical c27725 f27725 t27725 check27725
theorem check27738 : FifthStrict.CornerKernel.rawCheck f27738 t27738 c27738.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27738 : StrictCut c27738 := physical c27738 f27738 t27738 check27738
theorem check27762 : FifthStrict.CornerKernel.rawCheck f27762 t27762 c27762.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27762 : StrictCut c27762 := physical c27762 f27762 t27762 check27762
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27556
  · exact area27600
  · exact area27634
  · exact area27690
  · exact area27698
  · exact area27725
  · exact area27738
  · exact area27762
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0065
