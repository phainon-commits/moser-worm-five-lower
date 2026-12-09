import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0077
def c667 : Cut := ⟨667,[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,12835128513760705),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f667 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t667 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))
def c672 : Cut := ⟨672,[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,5439393586742556),(8610882487532388,12703835974543899),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]⟩
def f672 : AnnotatedLeaf := [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t672 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)
def c679 : Cut := ⟨679,[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2039772595028460,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f679 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t679 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)
def c680 : Cut := ⟨680,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12087383978125366),(10878787173485113,21757574346970226),(3729947504374759,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f680 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 3, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t680 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (0,1) .done .done) .done))
def c685 : Cut := ⟨685,[(14148475504056880,16506554754733027),(155633230544625685,162707468296654125),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,13992684042240130),(-5439393586742557,0),(0,4305441243766194)]⟩
def f685 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t685 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done)))
def c689 : Cut := ⟨689,[(16506554754733027,17685594380071100),(159170349420639905,162707468296654125),(0,7074237752028440),(10878787173485113,16318180760227669),(4843621399236968,5381801554707742),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f689 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t689 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))
def c696 : Cut := ⟨696,[(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f696 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t696 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)
def c708 : Cut := ⟨708,[(58951981266903670,61310060517579817),(209574293403842542,210458573122846097),(0,3537118876014220),(10198862975142293,10878787173485113),(-6396440933476105,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f708 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t708 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c667,c672,c679,c680,c685,c689,c696,c708]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f667,t667,c667.box),(f672,t672,c672.box),(f679,t679,c679.box),(f680,t680,c680.box),(f685,t685,c685.box),(f689,t689,c689.box),(f696,t696,c696.box),(f708,t708,c708.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check667 : FifthStrict.CornerKernel.rawCheck f667 t667 c667.box = true := check_of_batch batchCheckOK 0 rfl
theorem area667 : StrictCut c667 := physical c667 f667 t667 check667
theorem check672 : FifthStrict.CornerKernel.rawCheck f672 t672 c672.box = true := check_of_batch batchCheckOK 1 rfl
theorem area672 : StrictCut c672 := physical c672 f672 t672 check672
theorem check679 : FifthStrict.CornerKernel.rawCheck f679 t679 c679.box = true := check_of_batch batchCheckOK 2 rfl
theorem area679 : StrictCut c679 := physical c679 f679 t679 check679
theorem check680 : FifthStrict.CornerKernel.rawCheck f680 t680 c680.box = true := check_of_batch batchCheckOK 3 rfl
theorem area680 : StrictCut c680 := physical c680 f680 t680 check680
theorem check685 : FifthStrict.CornerKernel.rawCheck f685 t685 c685.box = true := check_of_batch batchCheckOK 4 rfl
theorem area685 : StrictCut c685 := physical c685 f685 t685 check685
theorem check689 : FifthStrict.CornerKernel.rawCheck f689 t689 c689.box = true := check_of_batch batchCheckOK 5 rfl
theorem area689 : StrictCut c689 := physical c689 f689 t689 check689
theorem check696 : FifthStrict.CornerKernel.rawCheck f696 t696 c696.box = true := check_of_batch batchCheckOK 6 rfl
theorem area696 : StrictCut c696 := physical c696 f696 t696 check696
theorem check708 : FifthStrict.CornerKernel.rawCheck f708 t708 c708.box = true := check_of_batch batchCheckOK 7 rfl
theorem area708 : StrictCut c708 := physical c708 f708 t708 check708
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area667
  · exact area672
  · exact area679
  · exact area680
  · exact area685
  · exact area689
  · exact area696
  · exact area708
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0077
