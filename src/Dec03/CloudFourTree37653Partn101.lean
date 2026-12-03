import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37653
def cn101 : Cut := ⟨37653,[(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨20603543026631168,[6, 12, 0, 9, 7, 2, 8, 10, 1, 3]⟩,(.cut 2 7 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3159249594723584,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20527680248406528,[11, 6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨12781784887546624,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6154184744051200,[12, 0, 9, 7, 2, 8, 10, 1, 3, 11, 6]⟩,(.cut 0 6 true (.side 0 true) (.cut 2 6 true (.side 7 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1533954050468608,[11, 6, 12, 0, 9, 7, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7297197486100224,[12, 0, 9, 7, 2, 8, 3, 6]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
end FifthStrict.CloudFourTree37653
