import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0484
def c12465 : Cut := ⟨12465,[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4905396374605684,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f12465 : AnnotatedLeaf := [⟨⟨44651999985982555,[0, 6, 12, 1, 4, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨25120210355406875,[0, 11, 2, 12, 9, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2285383696538505,[0, 2, 12, 9, 8, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t12465 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done))
def c12466 : Cut := ⟨12466,[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(915472997277424,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f12466 : AnnotatedLeaf := [⟨⟨16478966472684200,[0, 6, 3, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨52610285307063075,[0, 6, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2968342258180660,[0, 2, 3, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t12466 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (1,1) .done .done)))
def c12475 : Cut := ⟨12475,[(0,4716158501352293),(382008838609535774,396157314113592655),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(921439366063764,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f12475 : AnnotatedLeaf := [⟨⟨16153919205607531,[0, 12, 1, 8]⟩,.terminal⟩,⟨⟨5310117363122119,[0, 6, 12, 9, 4]⟩,.terminal⟩,⟨⟨50593557469198284,[0, 6, 12, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩]
def t12475 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,0) .done .done) .done))
def c12569 : Cut := ⟨12569,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(8072702332061613,8610882487532388),(-10878787173485114,-9518938776799475),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f12569 : AnnotatedLeaf := [⟨⟨2456573804998171,[4, 7, 0, 2, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨36795953942490719,[4, 7, 12, 9, 2, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨32805066290439044,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t12569 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (2,1) .done .done) .done) .done)
def c12590 : Cut := ⟨12590,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12590 : AnnotatedLeaf := [⟨⟨5843332966536462,[2, 3, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨52522701102949824,[2, 5, 12, 1, 9, 6, 4, 7, 11]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13691559968441648,[0, 8, 12, 1, 4, 10, 11]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t12590 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))
def c12592 : Cut := ⟨12592,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12592 : AnnotatedLeaf := [⟨⟨20588193518790830,[2, 3, 12, 1, 4, 7, 11]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨31364465578217281,[2, 1, 9, 4, 7, 11]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20104934940919824,[2, 5, 12, 1, 4, 7, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t12592 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c12630 : Cut := ⟨12630,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(0,3537118876014220),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f12630 : AnnotatedLeaf := [⟨⟨9981884777303664,[0, 9, 2, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27954170360899400,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨34121538899724870,[0, 9, 7, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t12630 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (2,3) .done .done) .done))
def c12745 : Cut := ⟨12745,[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f12745 : AnnotatedLeaf := [⟨⟨29259853560475261,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35955259073714124,[6, 2, 7, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6842481403738550,[9, 6, 2, 7, 1, 12]⟩,.terminal⟩]
def t12745 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)
def cuts : List Cut := [c12465,c12466,c12475,c12569,c12590,c12592,c12630,c12745]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12465,t12465,c12465.box),(f12466,t12466,c12466.box),(f12475,t12475,c12475.box),(f12569,t12569,c12569.box),(f12590,t12590,c12590.box),(f12592,t12592,c12592.box),(f12630,t12630,c12630.box),(f12745,t12745,c12745.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12465 : FifthStrict.CornerKernel.rawCheck f12465 t12465 c12465.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12465 : StrictCut c12465 := physical c12465 f12465 t12465 check12465
theorem check12466 : FifthStrict.CornerKernel.rawCheck f12466 t12466 c12466.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12466 : StrictCut c12466 := physical c12466 f12466 t12466 check12466
theorem check12475 : FifthStrict.CornerKernel.rawCheck f12475 t12475 c12475.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12475 : StrictCut c12475 := physical c12475 f12475 t12475 check12475
theorem check12569 : FifthStrict.CornerKernel.rawCheck f12569 t12569 c12569.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12569 : StrictCut c12569 := physical c12569 f12569 t12569 check12569
theorem check12590 : FifthStrict.CornerKernel.rawCheck f12590 t12590 c12590.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12590 : StrictCut c12590 := physical c12590 f12590 t12590 check12590
theorem check12592 : FifthStrict.CornerKernel.rawCheck f12592 t12592 c12592.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12592 : StrictCut c12592 := physical c12592 f12592 t12592 check12592
theorem check12630 : FifthStrict.CornerKernel.rawCheck f12630 t12630 c12630.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12630 : StrictCut c12630 := physical c12630 f12630 t12630 check12630
theorem check12745 : FifthStrict.CornerKernel.rawCheck f12745 t12745 c12745.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12745 : StrictCut c12745 := physical c12745 f12745 t12745 check12745
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12465
  · exact area12466
  · exact area12475
  · exact area12569
  · exact area12590
  · exact area12592
  · exact area12630
  · exact area12745
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0484
