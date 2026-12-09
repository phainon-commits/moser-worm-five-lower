import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0569
def c9462 : Cut := ⟨9462,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,14148475504056880),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]⟩
def f9462 : AnnotatedLeaf := [⟨⟨12883228746337644,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5402180878051368,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13376223025246120,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29170491738404197,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11225469649888605,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t9462 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
def c9694 : Cut := ⟨9694,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12373027486651116,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9694 : AnnotatedLeaf := [⟨⟨10079723785756989,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5495957783760055,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16526594364088855,[6, 2, 7, 10, 1, 4, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14975893252607541,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24979424851714493,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩]
def t9694 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)
def c9809 : Cut := ⟨9809,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f9809 : AnnotatedLeaf := [⟨⟨3209668761106015,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23647186391999024,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7365680713351245,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨18358826098820717,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19476232072650932,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t9809 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)
def c9871 : Cut := ⟨9871,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9871 : AnnotatedLeaf := [⟨⟨20084388602755425,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨3471704475914388,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨20214121959882173,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨23314282060240336,[6, 2, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨4973096939135611,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩]
def t9871 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c10118 : Cut := ⟨10118,[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f10118 : AnnotatedLeaf := [⟨⟨1675699349352,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13331303415363,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨71077318205180322,[0, 8, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨593079755504360,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨372189074478537,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t10118 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)
def c10311 : Cut := ⟨10311,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-25953704220580)]⟩
def f10311 : AnnotatedLeaf := [⟨⟨2353973300336602,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13918467084363201,[2, 7, 1, 5, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10955981670388429,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30529730058110675,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14299441924729026,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t10311 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c10623 : Cut := ⟨10623,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def f10623 : AnnotatedLeaf := [⟨⟨16576974240120601,[0, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6322099690167926,[2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12207377310136272,[2, 8, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13764200148127373,[0, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23186942649375762,[2, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t10623 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c10811 : Cut := ⟨10811,[(63078619955586927,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f10811 : AnnotatedLeaf := [⟨⟨1417980320243782,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14496017505522133,[2, 7, 10, 1, 11, 8, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20684323897672166,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15333638901740228,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20125633412749624,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10811 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def cuts : List Cut := [c9462,c9694,c9809,c9871,c10118,c10311,c10623,c10811]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9462,t9462,c9462.box),(f9694,t9694,c9694.box),(f9809,t9809,c9809.box),(f9871,t9871,c9871.box),(f10118,t10118,c10118.box),(f10311,t10311,c10311.box),(f10623,t10623,c10623.box),(f10811,t10811,c10811.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9462 : FifthStrict.CornerKernel.rawCheck f9462 t9462 c9462.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9462 : StrictCut c9462 := physical c9462 f9462 t9462 check9462
theorem check9694 : FifthStrict.CornerKernel.rawCheck f9694 t9694 c9694.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9694 : StrictCut c9694 := physical c9694 f9694 t9694 check9694
theorem check9809 : FifthStrict.CornerKernel.rawCheck f9809 t9809 c9809.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9809 : StrictCut c9809 := physical c9809 f9809 t9809 check9809
theorem check9871 : FifthStrict.CornerKernel.rawCheck f9871 t9871 c9871.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9871 : StrictCut c9871 := physical c9871 f9871 t9871 check9871
theorem check10118 : FifthStrict.CornerKernel.rawCheck f10118 t10118 c10118.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10118 : StrictCut c10118 := physical c10118 f10118 t10118 check10118
theorem check10311 : FifthStrict.CornerKernel.rawCheck f10311 t10311 c10311.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10311 : StrictCut c10311 := physical c10311 f10311 t10311 check10311
theorem check10623 : FifthStrict.CornerKernel.rawCheck f10623 t10623 c10623.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10623 : StrictCut c10623 := physical c10623 f10623 t10623 check10623
theorem check10811 : FifthStrict.CornerKernel.rawCheck f10811 t10811 c10811.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10811 : StrictCut c10811 := physical c10811 f10811 t10811 check10811
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9462
  · exact area9694
  · exact area9809
  · exact area9871
  · exact area10118
  · exact area10311
  · exact area10623
  · exact area10811
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0569
