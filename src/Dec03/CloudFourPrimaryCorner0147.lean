import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0147
def c26546 : Cut := ⟨26546,[(9432317002704587,14148475504056880),(141484755040568805,162707468296654125),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,14657581800282244),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f26546 : AnnotatedLeaf := [⟨⟨60405644253450240,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨11651949784477696,[1, 11, 4, 12, 0, 9, 2]⟩,.terminal⟩]
def t26546 : CornerProof.Search := (.branch (2,3) (.branch (0,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done) .done)
def c28203 : Cut := ⟨28203,[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9941036129858983,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f28203 : AnnotatedLeaf := [⟨⟨67818893878701568,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨4238700159226368,[9, 2, 1, 11, 5, 0]⟩,.terminal⟩]
def t28203 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done)
def c28206 : Cut := ⟨28206,[(61310060517579817,63668139768255964),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f28206 : AnnotatedLeaf := [⟨⟨66134661846036480,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨5922932191891456,[9, 2, 7, 1, 11, 5, 0]⟩,.terminal⟩]
def t28206 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done)
def c28207 : Cut := ⟨28207,[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9833787048044812,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f28207 : AnnotatedLeaf := [⟨⟨67818893878701568,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨4238700159226368,[9, 2, 1, 11, 5, 0]⟩,.terminal⟩]
def t28207 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done)
def c29601 : Cut := ⟨29601,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-6458161865649292,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f29601 : AnnotatedLeaf := [⟨⟨38881925315447552,[5, 0, 9, 6, 2, 7, 1, 11]⟩,.terminal⟩,⟨⟨33175668722480384,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩]
def t29601 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done)) .done)
def c30029 : Cut := ⟨30029,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8072702332061615,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f30029 : AnnotatedLeaf := [⟨⟨38209579601866752,[0, 6, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨33848014436061184,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩]
def t30029 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done .done)) .done))
def c30399 : Cut := ⟨30399,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(0,3537118876014220),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]⟩
def f30399 : AnnotatedLeaf := [⟨⟨34696928383831808,[7, 1, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨37360665654096128,[7, 1, 3, 4, 12, 0, 6, 2]⟩,.terminal⟩]
def t30399 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done))
def c31507 : Cut := ⟨31507,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f31507 : AnnotatedLeaf := [⟨⟨41627536297137920,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30430057740790016,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩]
def t31507 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done)
def cuts : List Cut := [c26546,c28203,c28206,c28207,c29601,c30029,c30399,c31507]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26546,t26546,c26546.box),(f28203,t28203,c28203.box),(f28206,t28206,c28206.box),(f28207,t28207,c28207.box),(f29601,t29601,c29601.box),(f30029,t30029,c30029.box),(f30399,t30399,c30399.box),(f31507,t31507,c31507.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26546 : FifthStrict.CornerKernel.rawCheck f26546 t26546 c26546.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26546 : StrictCut c26546 := physical c26546 f26546 t26546 check26546
theorem check28203 : FifthStrict.CornerKernel.rawCheck f28203 t28203 c28203.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28203 : StrictCut c28203 := physical c28203 f28203 t28203 check28203
theorem check28206 : FifthStrict.CornerKernel.rawCheck f28206 t28206 c28206.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28206 : StrictCut c28206 := physical c28206 f28206 t28206 check28206
theorem check28207 : FifthStrict.CornerKernel.rawCheck f28207 t28207 c28207.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28207 : StrictCut c28207 := physical c28207 f28207 t28207 check28207
theorem check29601 : FifthStrict.CornerKernel.rawCheck f29601 t29601 c29601.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29601 : StrictCut c29601 := physical c29601 f29601 t29601 check29601
theorem check30029 : FifthStrict.CornerKernel.rawCheck f30029 t30029 c30029.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30029 : StrictCut c30029 := physical c30029 f30029 t30029 check30029
theorem check30399 : FifthStrict.CornerKernel.rawCheck f30399 t30399 c30399.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30399 : StrictCut c30399 := physical c30399 f30399 t30399 check30399
theorem check31507 : FifthStrict.CornerKernel.rawCheck f31507 t31507 c31507.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31507 : StrictCut c31507 := physical c31507 f31507 t31507 check31507
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26546
  · exact area28203
  · exact area28206
  · exact area28207
  · exact area29601
  · exact area30029
  · exact area30399
  · exact area31507
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0147
