import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29255
def cn0 : Cut := ⟨29255,[(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-14958332363542032),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨9217867206176115,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29126666295949893,[4, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4037842401977264,[9, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14700149406314735,[2, 10, 1, 11, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14975068727509927,[2, 5, 1, 11, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨29255,[(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨9217867206176115,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29126666295949893,[4, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4037842401977264,[9, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14700149406314735,[2, 10, 1, 11, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14975068727509927,[2, 5, 1, 11, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨29255,[(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨9217867206176115,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29126666295949893,[4, 0, 2, 5, 10, 1, 6]⟩,.terminal⟩,⟨⟨4037842401977264,[9, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14700149406314735,[2, 10, 1, 11, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14975068727509927,[2, 5, 1, 11, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨29255,[(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (10763603109415485) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (10763603109415485) splitn1 arean10 arean11
def cn : Cut := ⟨29255,[(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-14958332363542032) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-14958332363542032) splitn arean0 arean1
end FifthStrict.CloudFourTree29255
