import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0462
def c27735 : Cut := ⟨27735,[(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10225422953944710),(-16318180760227671,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f27735 : AnnotatedLeaf := [⟨⟨23973339815201769,[4, 7, 0, 2, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨48084254222726166,[4, 7, 12, 0, 2, 1, 11, 6]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩]
def t27735 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)
def c27765 : Cut := ⟨27765,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27765 : AnnotatedLeaf := [⟨⟨19490704263952698,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨52566889773975237,[4, 7, 0, 2, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t27765 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c27769 : Cut := ⟨27769,[(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27769 : AnnotatedLeaf := [⟨⟨59731739631674502,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨12325854406253433,[0, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t27769 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (0,3) .done .done)))
def c27776 : Cut := ⟨27776,[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f27776 : AnnotatedLeaf := [⟨⟨47412819832098496,[4, 12, 0, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24644774205829439,[4, 12, 0, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t27776 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)
def c27910 : Cut := ⟨27910,[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]⟩
def f27910 : AnnotatedLeaf := [⟨⟨43520419923117109,[0, 2, 3, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28537174114810826,[0, 9, 8, 10, 3, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t27910 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)
def c28221 : Cut := ⟨28221,[(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28221 : AnnotatedLeaf := [⟨⟨29551317016756266,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42506277021171669,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t28221 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c28223 : Cut := ⟨28223,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-10225422953944712),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f28223 : AnnotatedLeaf := [⟨⟨34746946896570322,[0, 6, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37310647141357613,[0, 2, 1, 3, 5]⟩,.terminal⟩]
def t28223 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c28235 : Cut := ⟨28235,[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f28235 : AnnotatedLeaf := [⟨⟨19833941173607548,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨52223652864320387,[2, 10, 1, 4, 12, 0]⟩,.terminal⟩]
def t28235 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done .done) .done))
def cuts : List Cut := [c27735,c27765,c27769,c27776,c27910,c28221,c28223,c28235]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27735,t27735,c27735.box),(f27765,t27765,c27765.box),(f27769,t27769,c27769.box),(f27776,t27776,c27776.box),(f27910,t27910,c27910.box),(f28221,t28221,c28221.box),(f28223,t28223,c28223.box),(f28235,t28235,c28235.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27735 : FifthStrict.CornerKernel.rawCheck f27735 t27735 c27735.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27735 : StrictCut c27735 := physical c27735 f27735 t27735 check27735
theorem check27765 : FifthStrict.CornerKernel.rawCheck f27765 t27765 c27765.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27765 : StrictCut c27765 := physical c27765 f27765 t27765 check27765
theorem check27769 : FifthStrict.CornerKernel.rawCheck f27769 t27769 c27769.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27769 : StrictCut c27769 := physical c27769 f27769 t27769 check27769
theorem check27776 : FifthStrict.CornerKernel.rawCheck f27776 t27776 c27776.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27776 : StrictCut c27776 := physical c27776 f27776 t27776 check27776
theorem check27910 : FifthStrict.CornerKernel.rawCheck f27910 t27910 c27910.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27910 : StrictCut c27910 := physical c27910 f27910 t27910 check27910
theorem check28221 : FifthStrict.CornerKernel.rawCheck f28221 t28221 c28221.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28221 : StrictCut c28221 := physical c28221 f28221 t28221 check28221
theorem check28223 : FifthStrict.CornerKernel.rawCheck f28223 t28223 c28223.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28223 : StrictCut c28223 := physical c28223 f28223 t28223 check28223
theorem check28235 : FifthStrict.CornerKernel.rawCheck f28235 t28235 c28235.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28235 : StrictCut c28235 := physical c28235 f28235 t28235 check28235
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27735
  · exact area27765
  · exact area27769
  · exact area27776
  · exact area27910
  · exact area28221
  · exact area28223
  · exact area28235
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0462
