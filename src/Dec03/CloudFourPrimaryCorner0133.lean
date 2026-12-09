import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0133
def c749 : Cut := ⟨749,[(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-3498171010560034,-3229080932824647)]⟩
def f749 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 11, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t749 : CornerProof.Search := (.branch (1,1) (.branch (0,0) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done)
def c793 : Cut := ⟨793,[(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12211513271918862),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]⟩
def f793 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t793 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done))
def c796 : Cut := ⟨796,[(4716158501352293,9432317002704587),(119377762065479929,120262041784483484),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f796 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t796 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (1,0) (.branch (2,0) .done .done) .done) .done) .done)
def c797 : Cut := ⟨797,[(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12672295645057557),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,3399620991714097),(2152720621883097,4305441243766194)]⟩
def f797 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t797 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))
def c800 : Cut := ⟨800,[(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(679924198342819,1359848396685639),(0,2152720621883097)]⟩
def f800 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 3, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t800 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done)) .done)
def c802 : Cut := ⟨802,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(2152720621883097,4305441243766194)]⟩
def f802 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t802 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,0) (.branch (0,1) .done .done) .done)) .done)
def c863 : Cut := ⟨863,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-707591882509585),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f863 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t863 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done))
def c867 : Cut := ⟨867,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4258085713540409,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f867 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩]
def t867 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))
def cuts : List Cut := [c749,c793,c796,c797,c800,c802,c863,c867]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f749,t749,c749.box),(f793,t793,c793.box),(f796,t796,c796.box),(f797,t797,c797.box),(f800,t800,c800.box),(f802,t802,c802.box),(f863,t863,c863.box),(f867,t867,c867.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check749 : FifthStrict.CornerKernel.rawCheck f749 t749 c749.box = true := check_of_batch batchCheckOK 0 rfl
theorem area749 : StrictCut c749 := physical c749 f749 t749 check749
theorem check793 : FifthStrict.CornerKernel.rawCheck f793 t793 c793.box = true := check_of_batch batchCheckOK 1 rfl
theorem area793 : StrictCut c793 := physical c793 f793 t793 check793
theorem check796 : FifthStrict.CornerKernel.rawCheck f796 t796 c796.box = true := check_of_batch batchCheckOK 2 rfl
theorem area796 : StrictCut c796 := physical c796 f796 t796 check796
theorem check797 : FifthStrict.CornerKernel.rawCheck f797 t797 c797.box = true := check_of_batch batchCheckOK 3 rfl
theorem area797 : StrictCut c797 := physical c797 f797 t797 check797
theorem check800 : FifthStrict.CornerKernel.rawCheck f800 t800 c800.box = true := check_of_batch batchCheckOK 4 rfl
theorem area800 : StrictCut c800 := physical c800 f800 t800 check800
theorem check802 : FifthStrict.CornerKernel.rawCheck f802 t802 c802.box = true := check_of_batch batchCheckOK 5 rfl
theorem area802 : StrictCut c802 := physical c802 f802 t802 check802
theorem check863 : FifthStrict.CornerKernel.rawCheck f863 t863 c863.box = true := check_of_batch batchCheckOK 6 rfl
theorem area863 : StrictCut c863 := physical c863 f863 t863 check863
theorem check867 : FifthStrict.CornerKernel.rawCheck f867 t867 c867.box = true := check_of_batch batchCheckOK 7 rfl
theorem area867 : StrictCut c867 := physical c867 f867 t867 check867
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area749
  · exact area793
  · exact area796
  · exact area797
  · exact area800
  · exact area802
  · exact area863
  · exact area867
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0133
