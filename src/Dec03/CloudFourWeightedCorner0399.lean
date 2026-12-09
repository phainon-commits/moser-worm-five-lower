import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0399
def c29069 : Cut := ⟨29069,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f29069 : AnnotatedLeaf := [⟨⟨10510821549219147,[5, 10, 1, 3, 4, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4451517627830497,[0, 9, 8, 5, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13538612262257611,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1423083728707008,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42133558869913669,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29069 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c29211 : Cut := ⟨29211,[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(-12238635570170754,-10878787173485114),(4305441243766194,6409620988001582),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f29211 : AnnotatedLeaf := [⟨⟨3871233426949543,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25556149745635640,[9, 8, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14778573937382684,[9, 8, 3, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1876575747280002,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25975061180680064,[7, 0, 2, 1, 11, 6, 4]⟩,(.rotate 2 .terminal)⟩]
def t29211 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c29249 : Cut := ⟨29249,[(9432317002704587,14148475504056880),(120262041784483484,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(72293942946372,2152720621883097)]⟩
def f29249 : AnnotatedLeaf := [⟨⟨1626604635409924,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1178591805131484,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45755724915137816,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5926228665309812,[9, 5, 1, 11, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17570444016938897,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t29249 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done .done))
def c29301 : Cut := ⟨29301,[(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(0,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f29301 : AnnotatedLeaf := [⟨⟨8374898911089757,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21869642712731248,[8, 1, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨2447719584015573,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25869651487093838,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13495681342997518,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t29301 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c29307 : Cut := ⟨29307,[(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f29307 : AnnotatedLeaf := [⟨⟨11419932438312886,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5849675193582979,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7631955724692308,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23547139418198489,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23608891263141271,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t29307 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c29331 : Cut := ⟨29331,[(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]⟩
def f29331 : AnnotatedLeaf := [⟨⟨30935779891248494,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7592957354533491,[0, 9, 2, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10943634324375635,[0, 9, 3, 1, 6, 7]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16747551642858163,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨5837670824912150,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t29331 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c29353 : Cut := ⟨29353,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f29353 : AnnotatedLeaf := [⟨⟨3372513951657744,[0, 9, 2, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27629570167090313,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13953271925008304,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1213606320635362,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25888631673536210,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t29353 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done .done) .done)
def c29527 : Cut := ⟨29527,[(58951981266903670,60131020892241743),(328952055469322472,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f29527 : AnnotatedLeaf := [⟨⟨24324079793893413,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6536957781478487,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18230644790341686,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14874281899869197,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8091629772345150,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29527 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c29069,c29211,c29249,c29301,c29307,c29331,c29353,c29527]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29069,t29069,c29069.box),(f29211,t29211,c29211.box),(f29249,t29249,c29249.box),(f29301,t29301,c29301.box),(f29307,t29307,c29307.box),(f29331,t29331,c29331.box),(f29353,t29353,c29353.box),(f29527,t29527,c29527.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29069 : FifthStrict.CornerKernel.rawCheck f29069 t29069 c29069.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29069 : StrictCut c29069 := physical c29069 f29069 t29069 check29069
theorem check29211 : FifthStrict.CornerKernel.rawCheck f29211 t29211 c29211.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29211 : StrictCut c29211 := physical c29211 f29211 t29211 check29211
theorem check29249 : FifthStrict.CornerKernel.rawCheck f29249 t29249 c29249.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29249 : StrictCut c29249 := physical c29249 f29249 t29249 check29249
theorem check29301 : FifthStrict.CornerKernel.rawCheck f29301 t29301 c29301.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29301 : StrictCut c29301 := physical c29301 f29301 t29301 check29301
theorem check29307 : FifthStrict.CornerKernel.rawCheck f29307 t29307 c29307.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29307 : StrictCut c29307 := physical c29307 f29307 t29307 check29307
theorem check29331 : FifthStrict.CornerKernel.rawCheck f29331 t29331 c29331.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29331 : StrictCut c29331 := physical c29331 f29331 t29331 check29331
theorem check29353 : FifthStrict.CornerKernel.rawCheck f29353 t29353 c29353.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29353 : StrictCut c29353 := physical c29353 f29353 t29353 check29353
theorem check29527 : FifthStrict.CornerKernel.rawCheck f29527 t29527 c29527.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29527 : StrictCut c29527 := physical c29527 f29527 t29527 check29527
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29069
  · exact area29211
  · exact area29249
  · exact area29301
  · exact area29307
  · exact area29331
  · exact area29353
  · exact area29527
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0399
