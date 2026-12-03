import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35976
def cn : Cut := ⟨35976,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7479166181771014,7819128280942424),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨12877692862501314,[2, 10, 1, 3, 6, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨11811147732616454,[8, 10, 1, 3, 6, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨17581510711859280,[2, 10, 1, 3, 6, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨13586131205568063,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16201111525382821,[0, 9, 7, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35976
