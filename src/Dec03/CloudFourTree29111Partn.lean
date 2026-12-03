import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29111
def cn : Cut := ⟨29111,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,8610882487532388)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree29111
