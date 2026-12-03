import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree13165
def cn : Cut := ⟨13165,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def fn : AnnotatedLeaf := [⟨⟨62179827823555121,[2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8504311123883430,[2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1373455090489384,[2, 8, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree13165
