import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0338
def c20155 : Cut := ⟨20155,[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]⟩
def f20155 : AnnotatedLeaf := [⟨⟨25275300491515460,[0, 9, 2, 5, 10, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨4557067515068143,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28242993726946620,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨13982232304397711,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20155 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c20200 : Cut := ⟨20200,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20200 : AnnotatedLeaf := [⟨⟨19499886779333733,[0, 9, 2, 5, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13925272289520204,[0, 9, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27070519033909611,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11561915935164386,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t20200 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c20210 : Cut := ⟨20210,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20210 : AnnotatedLeaf := [⟨⟨6626030046966215,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨553371337445850,[9, 8, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨43080068255788769,[9, 8, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨21798124397727100,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20210 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def c20235 : Cut := ⟨20235,[(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]⟩
def f20235 : AnnotatedLeaf := [⟨⟨1003535735872680,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨55663122300012,[4, 0, 8, 3, 6]⟩,.terminal⟩,⟨⟨14457291160412765,[0, 8, 3, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨56541104019342476,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩]
def t20235 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c20238 : Cut := ⟨20238,[(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]⟩
def f20238 : AnnotatedLeaf := [⟨⟨1003535735872680,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨55663122300012,[4, 0, 8, 3, 6]⟩,.terminal⟩,⟨⟨14457291160412765,[0, 8, 3, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨56541104019342476,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩]
def t20238 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c20239 : Cut := ⟨20239,[(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]⟩
def f20239 : AnnotatedLeaf := [⟨⟨1003535735872680,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨55663122300012,[4, 0, 8, 3, 6]⟩,.terminal⟩,⟨⟨14457291160412765,[0, 8, 3, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨56541104019342476,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩]
def t20239 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c20247 : Cut := ⟨20247,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-7899702857415655,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f20247 : AnnotatedLeaf := [⟨⟨23177038621305625,[0, 7, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13041799781524647,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨15620448085964730,[0, 2, 10, 1, 11, 4, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20218307549132932,[0, 9, 8, 10, 1, 11, 4, 6, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20247 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c20416 : Cut := ⟨20416,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20416 : AnnotatedLeaf := [⟨⟨26449066286073374,[0, 7, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨26998329115130701,[4, 12, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10928319336525683,[5, 0, 7, 10, 1, 8]⟩,.terminal⟩,⟨⟨7681879300198176,[4, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t20416 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c20155,c20200,c20210,c20235,c20238,c20239,c20247,c20416]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20155,t20155,c20155.box),(f20200,t20200,c20200.box),(f20210,t20210,c20210.box),(f20235,t20235,c20235.box),(f20238,t20238,c20238.box),(f20239,t20239,c20239.box),(f20247,t20247,c20247.box),(f20416,t20416,c20416.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20155 : FifthStrict.CornerKernel.rawCheck f20155 t20155 c20155.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20155 : StrictCut c20155 := physical c20155 f20155 t20155 check20155
theorem check20200 : FifthStrict.CornerKernel.rawCheck f20200 t20200 c20200.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20200 : StrictCut c20200 := physical c20200 f20200 t20200 check20200
theorem check20210 : FifthStrict.CornerKernel.rawCheck f20210 t20210 c20210.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20210 : StrictCut c20210 := physical c20210 f20210 t20210 check20210
theorem check20235 : FifthStrict.CornerKernel.rawCheck f20235 t20235 c20235.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20235 : StrictCut c20235 := physical c20235 f20235 t20235 check20235
theorem check20238 : FifthStrict.CornerKernel.rawCheck f20238 t20238 c20238.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20238 : StrictCut c20238 := physical c20238 f20238 t20238 check20238
theorem check20239 : FifthStrict.CornerKernel.rawCheck f20239 t20239 c20239.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20239 : StrictCut c20239 := physical c20239 f20239 t20239 check20239
theorem check20247 : FifthStrict.CornerKernel.rawCheck f20247 t20247 c20247.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20247 : StrictCut c20247 := physical c20247 f20247 t20247 check20247
theorem check20416 : FifthStrict.CornerKernel.rawCheck f20416 t20416 c20416.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20416 : StrictCut c20416 := physical c20416 f20416 t20416 check20416
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20155
  · exact area20200
  · exact area20210
  · exact area20235
  · exact area20238
  · exact area20239
  · exact area20247
  · exact area20416
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0338
