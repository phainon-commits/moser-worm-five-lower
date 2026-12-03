import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37653
def cn1001 : Cut := ⟨37653,[(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def fn1001 : AnnotatedLeaf := [⟨⟨20603543026631168,[6, 12, 0, 9, 7, 2, 8, 10, 1, 3]⟩,(.cut 2 7 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3159249594723584,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20527680248406528,[11, 6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨12781784887546624,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6154184744051200,[12, 0, 9, 7, 2, 8, 10, 1, 3, 11, 6]⟩,(.cut 0 6 true (.side 0 true) (.cut 2 6 true (.side 7 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1533954050468608,[11, 6, 12, 0, 9, 7, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7297197486100224,[12, 0, 9, 7, 2, 8, 3, 6]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn1001 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (2,3) .done (.branch (1,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)) .done) .done)
theorem checkn1001 : CornerKernel.rawCheck fn1001 tn1001 cn1001.box = true := by decide +kernel
theorem arean1001 : StrictCut cn1001 := physical cn1001 fn1001 tn1001 checkn1001
end FifthStrict.CloudFourTree37653
