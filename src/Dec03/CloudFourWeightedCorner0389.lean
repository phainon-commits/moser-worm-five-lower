import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0389
def c20989 : Cut := ⟨20989,[(0,9432317002704587),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,0),(4305441243766194,8610882487532388),(-8159090380113836,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20989 : AnnotatedLeaf := [⟨⟨290817172010896,[0, 2, 5, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨45360951424479805,[4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨1970967232396407,[9, 5, 3, 1, 4, 8]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨397603428005348,[0, 2, 5, 3, 1, 11, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24037254781035478,[0, 2, 5, 3, 1, 7]⟩,(.rotate 5 .terminal)⟩]
def t20989 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
def c21043 : Cut := ⟨21043,[(73100456770960552,75458536021636699),(28296951008113761,35371188760142201),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-6458161865649292,0)]⟩
def f21043 : AnnotatedLeaf := [⟨⟨6471148524063519,[0, 5, 6, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8352061994393754,[0, 9, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30177204552945706,[0, 9, 5, 6, 10, 1, 11, 7, 4]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9341349206725850,[0, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17715829759799104,[0, 5, 6, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t21043 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def c21157 : Cut := ⟨21157,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-15069044353181680,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f21157 : AnnotatedLeaf := [⟨⟨5361431377276378,[0, 2, 1, 11, 6, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2377357721338140,[0, 9, 2, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15374356486403240,[0, 2, 10, 1, 6, 12, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37922963248051151,[0, 9, 8, 5, 10, 1, 6, 12, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩,⟨⟨11021485204859025,[0, 7, 8, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t21157 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c21182 : Cut := ⟨21182,[(0,9432317002704587),(120262041784483484,122030601222490594),(0,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def f21182 : AnnotatedLeaf := [⟨⟨3400183779537932,[4, 7, 0, 2, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36307095552814244,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨24702502498774578,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1818535803364072,[4, 7, 9, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5829276403437107,[9, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t21182 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c21262 : Cut := ⟨21262,[(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(227537705845445,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f21262 : AnnotatedLeaf := [⟨⟨2378107696776886,[2, 1, 11, 4, 7, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30825183662133667,[2, 5, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13364487594742138,[2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16667941115928368,[4, 12, 0, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8821873968346874,[2, 5, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21262 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done .done))
def c21339 : Cut := ⟨21339,[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21339 : AnnotatedLeaf := [⟨⟨10578986859167714,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26124228418689817,[0, 9, 8, 5, 10, 1, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10882021755941860,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23422514753533922,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1049842250594620,[0, 2, 5, 3, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t21339 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c21354 : Cut := ⟨21354,[(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,0)]⟩
def f21354 : AnnotatedLeaf := [⟨⟨7205390901256883,[0, 9, 2, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12943095505384276,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5464198476741390,[0, 7, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18303434345419851,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28141474809125533,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t21354 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def c21362 : Cut := ⟨21362,[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f21362 : AnnotatedLeaf := [⟨⟨14755312809255257,[0, 9, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13551110651955988,[0, 9, 7, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25064644535923458,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15190306922844277,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3496219117948952,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t21362 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c20989,c21043,c21157,c21182,c21262,c21339,c21354,c21362]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20989,t20989,c20989.box),(f21043,t21043,c21043.box),(f21157,t21157,c21157.box),(f21182,t21182,c21182.box),(f21262,t21262,c21262.box),(f21339,t21339,c21339.box),(f21354,t21354,c21354.box),(f21362,t21362,c21362.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20989 : FifthStrict.CornerKernel.rawCheck f20989 t20989 c20989.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20989 : StrictCut c20989 := physical c20989 f20989 t20989 check20989
theorem check21043 : FifthStrict.CornerKernel.rawCheck f21043 t21043 c21043.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21043 : StrictCut c21043 := physical c21043 f21043 t21043 check21043
theorem check21157 : FifthStrict.CornerKernel.rawCheck f21157 t21157 c21157.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21157 : StrictCut c21157 := physical c21157 f21157 t21157 check21157
theorem check21182 : FifthStrict.CornerKernel.rawCheck f21182 t21182 c21182.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21182 : StrictCut c21182 := physical c21182 f21182 t21182 check21182
theorem check21262 : FifthStrict.CornerKernel.rawCheck f21262 t21262 c21262.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21262 : StrictCut c21262 := physical c21262 f21262 t21262 check21262
theorem check21339 : FifthStrict.CornerKernel.rawCheck f21339 t21339 c21339.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21339 : StrictCut c21339 := physical c21339 f21339 t21339 check21339
theorem check21354 : FifthStrict.CornerKernel.rawCheck f21354 t21354 c21354.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21354 : StrictCut c21354 := physical c21354 f21354 t21354 check21354
theorem check21362 : FifthStrict.CornerKernel.rawCheck f21362 t21362 c21362.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21362 : StrictCut c21362 := physical c21362 f21362 t21362 check21362
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20989
  · exact area21043
  · exact area21157
  · exact area21182
  · exact area21262
  · exact area21339
  · exact area21354
  · exact area21362
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0389
