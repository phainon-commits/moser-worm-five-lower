import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0488
def c17327 : Cut := ⟨17327,[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17327 : AnnotatedLeaf := [⟨⟨5214257493663058,[0, 7, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25825153354527185,[0, 9, 8, 1, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41018183189737691,[0, 9, 7, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t17327 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)
def c17544 : Cut := ⟨17544,[(0,4716158501352293),(226375608064910089,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(0,12916323731298582),(5439393586742556,21757574346970226),(3221067407791687,17221764975064777),(0,5439393586742556),(6458161865649291,8610882487532388)]⟩
def f17544 : AnnotatedLeaf := [⟨⟨3109800178361179,[0, 9, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨40897206014377201,[0, 9, 3, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28050587845189554,[0, 9, 2, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t17544 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)
def c17562 : Cut := ⟨17562,[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f17562 : AnnotatedLeaf := [⟨⟨25303141095893518,[0, 9, 6, 2, 10, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨33215750621322870,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨13538702320711547,[7, 10, 3, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t17562 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)
def c17604 : Cut := ⟨17604,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8620982800488684),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17604 : AnnotatedLeaf := [⟨⟨457672727667988,[4, 9, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42505702289801622,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29094219020458324,[4, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t17604 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done))
def c17629 : Cut := ⟨17629,[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-150930395319963)]⟩
def f17629 : AnnotatedLeaf := [⟨⟨24617425682761065,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27289421213570364,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20150747141596505,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t17629 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done))
def c17848 : Cut := ⟨17848,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f17848 : AnnotatedLeaf := [⟨⟨2752430901018046,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21405643688594699,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨47899519448315190,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t17848 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def c18166 : Cut := ⟨18166,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18166 : AnnotatedLeaf := [⟨⟨6045847670091768,[2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16761697213847852,[2, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49250049153988314,[4, 7, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩]
def t18166 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c18321 : Cut := ⟨18321,[(60720540704910780,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2421810699618486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,0)]⟩
def f18321 : AnnotatedLeaf := [⟨⟨54033265703757149,[2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11640347599855721,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨6383980734315065,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18321 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c17327,c17544,c17562,c17604,c17629,c17848,c18166,c18321]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17327,t17327,c17327.box),(f17544,t17544,c17544.box),(f17562,t17562,c17562.box),(f17604,t17604,c17604.box),(f17629,t17629,c17629.box),(f17848,t17848,c17848.box),(f18166,t18166,c18166.box),(f18321,t18321,c18321.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17327 : FifthStrict.CornerKernel.rawCheck f17327 t17327 c17327.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17327 : StrictCut c17327 := physical c17327 f17327 t17327 check17327
theorem check17544 : FifthStrict.CornerKernel.rawCheck f17544 t17544 c17544.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17544 : StrictCut c17544 := physical c17544 f17544 t17544 check17544
theorem check17562 : FifthStrict.CornerKernel.rawCheck f17562 t17562 c17562.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17562 : StrictCut c17562 := physical c17562 f17562 t17562 check17562
theorem check17604 : FifthStrict.CornerKernel.rawCheck f17604 t17604 c17604.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17604 : StrictCut c17604 := physical c17604 f17604 t17604 check17604
theorem check17629 : FifthStrict.CornerKernel.rawCheck f17629 t17629 c17629.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17629 : StrictCut c17629 := physical c17629 f17629 t17629 check17629
theorem check17848 : FifthStrict.CornerKernel.rawCheck f17848 t17848 c17848.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17848 : StrictCut c17848 := physical c17848 f17848 t17848 check17848
theorem check18166 : FifthStrict.CornerKernel.rawCheck f18166 t18166 c18166.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18166 : StrictCut c18166 := physical c18166 f18166 t18166 check18166
theorem check18321 : FifthStrict.CornerKernel.rawCheck f18321 t18321 c18321.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18321 : StrictCut c18321 := physical c18321 f18321 t18321 check18321
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17327
  · exact area17544
  · exact area17562
  · exact area17604
  · exact area17629
  · exact area17848
  · exact area18166
  · exact area18321
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0488
