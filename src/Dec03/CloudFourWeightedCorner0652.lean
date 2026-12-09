import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0652
def c13048 : Cut := ⟨13048,[(71331897332953441,71921417145622478),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-266109415358008)]⟩
def f13048 : AnnotatedLeaf := [⟨⟨25625610574601073,[6, 2, 7, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46431983463326862,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13048 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done)
def c13056 : Cut := ⟨13056,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f13056 : AnnotatedLeaf := [⟨⟨34729890359658386,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨37327703678269549,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t13056 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done)
def c13082 : Cut := ⟨13082,[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(4413436842254598,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]⟩
def f13082 : AnnotatedLeaf := [⟨⟨57321566017320361,[9, 2, 6, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14736028020607574,[9, 2, 6, 1, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t13082 : CornerProof.Search := (.branch (1,1) (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done) .done)
def c13169 : Cut := ⟨13169,[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f13169 : AnnotatedLeaf := [⟨⟨58188325919300325,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13869268118627610,[4, 7, 12, 9, 8, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t13169 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done)
def c13243 : Cut := ⟨13243,[(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f13243 : AnnotatedLeaf := [⟨⟨56597275940313991,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15460318097613944,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t13243 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done)
def c13334 : Cut := ⟨13334,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f13334 : AnnotatedLeaf := [⟨⟨52180888267525945,[4, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19876705770401990,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t13334 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,3) .done .done))) .done)
def c15557 : Cut := ⟨15557,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15557 : AnnotatedLeaf := [⟨⟨28336083779762715,[0, 8, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨43721510258165220,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t15557 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (2,3) .done .done))) .done)
def c15925 : Cut := ⟨15925,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15925 : AnnotatedLeaf := [⟨⟨34240293595815804,[0, 9, 2, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37817300442112131,[0, 2, 10, 1, 3, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t15925 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (0,1) .done .done) .done) .done))
def cuts : List Cut := [c13048,c13056,c13082,c13169,c13243,c13334,c15557,c15925]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13048,t13048,c13048.box),(f13056,t13056,c13056.box),(f13082,t13082,c13082.box),(f13169,t13169,c13169.box),(f13243,t13243,c13243.box),(f13334,t13334,c13334.box),(f15557,t15557,c15557.box),(f15925,t15925,c15925.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13048 : FifthStrict.CornerKernel.rawCheck f13048 t13048 c13048.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13048 : StrictCut c13048 := physical c13048 f13048 t13048 check13048
theorem check13056 : FifthStrict.CornerKernel.rawCheck f13056 t13056 c13056.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13056 : StrictCut c13056 := physical c13056 f13056 t13056 check13056
theorem check13082 : FifthStrict.CornerKernel.rawCheck f13082 t13082 c13082.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13082 : StrictCut c13082 := physical c13082 f13082 t13082 check13082
theorem check13169 : FifthStrict.CornerKernel.rawCheck f13169 t13169 c13169.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13169 : StrictCut c13169 := physical c13169 f13169 t13169 check13169
theorem check13243 : FifthStrict.CornerKernel.rawCheck f13243 t13243 c13243.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13243 : StrictCut c13243 := physical c13243 f13243 t13243 check13243
theorem check13334 : FifthStrict.CornerKernel.rawCheck f13334 t13334 c13334.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13334 : StrictCut c13334 := physical c13334 f13334 t13334 check13334
theorem check15557 : FifthStrict.CornerKernel.rawCheck f15557 t15557 c15557.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15557 : StrictCut c15557 := physical c15557 f15557 t15557 check15557
theorem check15925 : FifthStrict.CornerKernel.rawCheck f15925 t15925 c15925.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15925 : StrictCut c15925 := physical c15925 f15925 t15925 check15925
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13048
  · exact area13056
  · exact area13082
  · exact area13169
  · exact area13243
  · exact area13334
  · exact area15557
  · exact area15925
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0652
