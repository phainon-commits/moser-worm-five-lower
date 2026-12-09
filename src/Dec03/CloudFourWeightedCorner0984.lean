import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0984
def c26889 : Cut := ⟨26889,[(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26889 : AnnotatedLeaf := [⟨⟨50422263115035375,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨217132228761266,[0, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21418198694131293,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26889 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done))) .done) .done))
def c27092 : Cut := ⟨27092,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f27092 : AnnotatedLeaf := [⟨⟨17168027664023021,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨51139299132414617,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨3750267241490297,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩]
def t27092 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done)) .done))))
def c27834 : Cut := ⟨27834,[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f27834 : AnnotatedLeaf := [⟨⟨18954452422801520,[0, 9, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5562038416479239,[0, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47541103198647176,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t27834 : CornerProof.Search := (.branch (2,3) (.branch (0,0) (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,1) .done .done))) .done)) .done) .done)
def c27941 : Cut := ⟨27941,[(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,18569874099074655),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
def f27941 : AnnotatedLeaf := [⟨⟨17019386466408049,[0, 9, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23443609853783823,[0, 9, 8, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31594597717736063,[0, 9, 2, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t27941 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (2,1) (.branch (2,0) (.branch (1,1) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done) .done) .done) .done)
def c28591 : Cut := ⟨28591,[(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-6799241983428197,-6119317785085377),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f28591 : AnnotatedLeaf := [⟨⟨13097066010596699,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27413146840722060,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31547381186609176,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28591 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (0,1) (.branch (1,0) .done (.branch (2,3) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)) .done) .done) .done)
def c28695 : Cut := ⟨28695,[(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]⟩
def f28695 : AnnotatedLeaf := [⟨⟨8752062562382359,[0, 6, 7, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨57355919892921833,[2, 7, 1, 0, 6]⟩,.terminal⟩,⟨⟨5949611582623742,[0, 6, 7, 1, 4]⟩,.terminal⟩]
def t28695 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,0) (.branch (1,0) (.branch (0,2) (.branch (1,2) (.branch (0,1) .done .done) .done) .done) .done) .done)))
def c28988 : Cut := ⟨28988,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28988 : AnnotatedLeaf := [⟨⟨20513660241994541,[5, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13377114967521344,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨38166818828412050,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28988 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (1,0) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)) .done)) .done)
def c29830 : Cut := ⟨29830,[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15283331388059491,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f29830 : AnnotatedLeaf := [⟨⟨47089305806507767,[0, 6, 7, 8, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨5474781863808117,[0, 7, 10, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19493506367612051,[0, 6, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29830 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done) .done) .done))
def cuts : List Cut := [c26889,c27092,c27834,c27941,c28591,c28695,c28988,c29830]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26889,t26889,c26889.box),(f27092,t27092,c27092.box),(f27834,t27834,c27834.box),(f27941,t27941,c27941.box),(f28591,t28591,c28591.box),(f28695,t28695,c28695.box),(f28988,t28988,c28988.box),(f29830,t29830,c29830.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26889 : FifthStrict.CornerKernel.rawCheck f26889 t26889 c26889.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26889 : StrictCut c26889 := physical c26889 f26889 t26889 check26889
theorem check27092 : FifthStrict.CornerKernel.rawCheck f27092 t27092 c27092.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27092 : StrictCut c27092 := physical c27092 f27092 t27092 check27092
theorem check27834 : FifthStrict.CornerKernel.rawCheck f27834 t27834 c27834.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27834 : StrictCut c27834 := physical c27834 f27834 t27834 check27834
theorem check27941 : FifthStrict.CornerKernel.rawCheck f27941 t27941 c27941.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27941 : StrictCut c27941 := physical c27941 f27941 t27941 check27941
theorem check28591 : FifthStrict.CornerKernel.rawCheck f28591 t28591 c28591.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28591 : StrictCut c28591 := physical c28591 f28591 t28591 check28591
theorem check28695 : FifthStrict.CornerKernel.rawCheck f28695 t28695 c28695.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28695 : StrictCut c28695 := physical c28695 f28695 t28695 check28695
theorem check28988 : FifthStrict.CornerKernel.rawCheck f28988 t28988 c28988.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28988 : StrictCut c28988 := physical c28988 f28988 t28988 check28988
theorem check29830 : FifthStrict.CornerKernel.rawCheck f29830 t29830 c29830.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29830 : StrictCut c29830 := physical c29830 f29830 t29830 check29830
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26889
  · exact area27092
  · exact area27834
  · exact area27941
  · exact area28591
  · exact area28695
  · exact area28988
  · exact area29830
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0984
