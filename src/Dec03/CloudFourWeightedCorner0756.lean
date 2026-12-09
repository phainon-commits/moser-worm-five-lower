import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0756
def c30486 : Cut := ⟨30486,[(0,9432317002704587),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f30486 : AnnotatedLeaf := [⟨⟨28576389730983711,[9, 5, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22534744898167646,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10782305513832841,[0, 2, 5, 1, 6, 7, 8, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4740660681016776,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5423493213926959,[4, 8, 9, 5, 1, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t30486 : CornerProof.Search := (.branch (0,3) (.branch (2,3) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def c30522 : Cut := ⟨30522,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f30522 : AnnotatedLeaf := [⟨⟨31280664974251774,[2, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2301730538206761,[5, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6548294026287722,[5, 10, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨9620579507983282,[0, 5, 10, 1, 3, 7]⟩,.terminal⟩,⟨⟨22306324991198394,[0, 5, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t30522 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done .done)) .done) .done)
def c30685 : Cut := ⟨30685,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-2719696793371279,0),(8610882487532388,9687242798473936),(0,1359848396685639),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30685 : AnnotatedLeaf := [⟨⟨18937503775062311,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2107616098837462,[0, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14629269651008801,[0, 9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9461552577282029,[0, 9, 5, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26921651935737330,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30685 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))
def c30687 : Cut := ⟨30687,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30687 : AnnotatedLeaf := [⟨⟨17161874738125717,[0, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17976640762551673,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18750402341032753,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2553280644631812,[0, 9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15615395551585978,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t30687 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done) .done)
def c30805 : Cut := ⟨30805,[(0,4716158501352293),(113187804032455044,141484755040568805),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,12850223138559771),(0,5439393586742556),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f30805 : AnnotatedLeaf := [⟨⟨7334058166150106,[9, 8, 1, 4, 7, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29823035971694939,[9, 2, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10873562565571799,[9, 1, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨16746911483192730,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7280025851318360,[9, 2, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30805 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,3) .done .done)) .done))
def c30891 : Cut := ⟨30891,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f30891 : AnnotatedLeaf := [⟨⟨16560297030943978,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8550138881057276,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2867311677541679,[0, 9, 8, 5, 3, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18646657943066463,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25433188505318537,[0, 8, 10, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t30891 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) (.branch (2,0) (.branch (1,3) .done .done) .done) .done))
def c30924 : Cut := ⟨30924,[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-1076360310941549,0)]⟩
def f30924 : AnnotatedLeaf := [⟨⟨15798926675946145,[0, 9, 8, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨28010662101427425,[2, 10, 1, 11, 6, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨16413344702657769,[0, 7, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨542346885846017,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11292313672050577,[0, 9, 7, 8, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩]
def t30924 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)
def c31148 : Cut := ⟨31148,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(0,1076360310941548)]⟩
def f31148 : AnnotatedLeaf := [⟨⟨7065629144782423,[4, 12, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10992055370244460,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1648038240440704,[2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23510413008064505,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28841458274395842,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31148 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done)) .done)
def cuts : List Cut := [c30486,c30522,c30685,c30687,c30805,c30891,c30924,c31148]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30486,t30486,c30486.box),(f30522,t30522,c30522.box),(f30685,t30685,c30685.box),(f30687,t30687,c30687.box),(f30805,t30805,c30805.box),(f30891,t30891,c30891.box),(f30924,t30924,c30924.box),(f31148,t31148,c31148.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30486 : FifthStrict.CornerKernel.rawCheck f30486 t30486 c30486.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30486 : StrictCut c30486 := physical c30486 f30486 t30486 check30486
theorem check30522 : FifthStrict.CornerKernel.rawCheck f30522 t30522 c30522.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30522 : StrictCut c30522 := physical c30522 f30522 t30522 check30522
theorem check30685 : FifthStrict.CornerKernel.rawCheck f30685 t30685 c30685.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30685 : StrictCut c30685 := physical c30685 f30685 t30685 check30685
theorem check30687 : FifthStrict.CornerKernel.rawCheck f30687 t30687 c30687.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30687 : StrictCut c30687 := physical c30687 f30687 t30687 check30687
theorem check30805 : FifthStrict.CornerKernel.rawCheck f30805 t30805 c30805.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30805 : StrictCut c30805 := physical c30805 f30805 t30805 check30805
theorem check30891 : FifthStrict.CornerKernel.rawCheck f30891 t30891 c30891.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30891 : StrictCut c30891 := physical c30891 f30891 t30891 check30891
theorem check30924 : FifthStrict.CornerKernel.rawCheck f30924 t30924 c30924.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30924 : StrictCut c30924 := physical c30924 f30924 t30924 check30924
theorem check31148 : FifthStrict.CornerKernel.rawCheck f31148 t31148 c31148.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31148 : StrictCut c31148 := physical c31148 f31148 t31148 check31148
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30486
  · exact area30522
  · exact area30685
  · exact area30687
  · exact area30805
  · exact area30891
  · exact area30924
  · exact area31148
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0756
