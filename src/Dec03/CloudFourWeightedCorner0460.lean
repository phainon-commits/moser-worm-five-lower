import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0460
def c26442 : Cut := ⟨26442,[(9432317002704587,14148475504056880),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,10878787173485113),(4305441243766194,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]⟩
def f26442 : AnnotatedLeaf := [⟨⟨11573189706039590,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨60484404331888345,[0, 9, 2, 1, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t26442 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)
def c26486 : Cut := ⟨26486,[(4716158501352293,9432317002704587),(120262041784483484,141484755040568805),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]⟩
def f26486 : AnnotatedLeaf := [⟨⟨65488847544436457,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6568746493491478,[4, 0, 2, 3, 1, 11]⟩,.terminal⟩]
def t26486 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (0,1) .done .done) .done) .done)
def c26488 : Cut := ⟨26488,[(9432317002704587,14148475504056880),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f26488 : AnnotatedLeaf := [⟨⟨35245722428799050,[0, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨36811871609128885,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t26488 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (2,0) .done .done) .done) .done)
def c26529 : Cut := ⟨26529,[(0,9432317002704587),(113187804032455044,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-5439393586742557),(4305441243766194,12916323731298582),(0,5439393586742556),(8610882487532388,10763603109415485)]⟩
def f26529 : AnnotatedLeaf := [⟨⟨24010432470539109,[2, 3, 1, 9, 4, 10, 11]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48047161567388826,[4, 11, 2, 12, 1, 9]⟩,(.rotate 5 .terminal)⟩]
def t26529 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)
def c26695 : Cut := ⟨26695,[(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f26695 : AnnotatedLeaf := [⟨⟨25557764026358722,[2, 7, 10, 1, 4, 12, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46499830011569213,[5, 9, 2, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩]
def t26695 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)
def c26736 : Cut := ⟨26736,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26736 : AnnotatedLeaf := [⟨⟨29661893574147921,[2, 7, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨42395700463780014,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t26736 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c26952 : Cut := ⟨26952,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f26952 : AnnotatedLeaf := [⟨⟨35742545344344537,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36315048693583398,[9, 6, 2, 7, 10, 1, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26952 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (1,3) .done .done)))
def c26967 : Cut := ⟨26967,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26967 : AnnotatedLeaf := [⟨⟨13993122800930228,[0, 9, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨58064471236997707,[0, 9, 6, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t26967 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c26442,c26486,c26488,c26529,c26695,c26736,c26952,c26967]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26442,t26442,c26442.box),(f26486,t26486,c26486.box),(f26488,t26488,c26488.box),(f26529,t26529,c26529.box),(f26695,t26695,c26695.box),(f26736,t26736,c26736.box),(f26952,t26952,c26952.box),(f26967,t26967,c26967.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26442 : FifthStrict.CornerKernel.rawCheck f26442 t26442 c26442.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26442 : StrictCut c26442 := physical c26442 f26442 t26442 check26442
theorem check26486 : FifthStrict.CornerKernel.rawCheck f26486 t26486 c26486.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26486 : StrictCut c26486 := physical c26486 f26486 t26486 check26486
theorem check26488 : FifthStrict.CornerKernel.rawCheck f26488 t26488 c26488.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26488 : StrictCut c26488 := physical c26488 f26488 t26488 check26488
theorem check26529 : FifthStrict.CornerKernel.rawCheck f26529 t26529 c26529.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26529 : StrictCut c26529 := physical c26529 f26529 t26529 check26529
theorem check26695 : FifthStrict.CornerKernel.rawCheck f26695 t26695 c26695.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26695 : StrictCut c26695 := physical c26695 f26695 t26695 check26695
theorem check26736 : FifthStrict.CornerKernel.rawCheck f26736 t26736 c26736.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26736 : StrictCut c26736 := physical c26736 f26736 t26736 check26736
theorem check26952 : FifthStrict.CornerKernel.rawCheck f26952 t26952 c26952.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26952 : StrictCut c26952 := physical c26952 f26952 t26952 check26952
theorem check26967 : FifthStrict.CornerKernel.rawCheck f26967 t26967 c26967.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26967 : StrictCut c26967 := physical c26967 f26967 t26967 check26967
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26442
  · exact area26486
  · exact area26488
  · exact area26529
  · exact area26695
  · exact area26736
  · exact area26952
  · exact area26967
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0460
