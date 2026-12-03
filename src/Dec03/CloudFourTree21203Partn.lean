import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21203
def cn0 : Cut := ⟨21203,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨22713163536230822,[0, 2, 3, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22664384075889253,[2, 3, 10, 1, 4, 7, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6331836328447113,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9149609848372286,[2, 10, 1, 4, 7, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11198600248988460,[4, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,1) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done .done))) (.branch (0,1) .done (.branch (1,3) .done .done))) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨21203,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨22713163536230822,[0, 2, 3, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22664384075889253,[2, 3, 10, 1, 4, 7, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6331836328447113,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9149609848372286,[2, 10, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11198600248988460,[4, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨21203,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨22713163536230822,[0, 2, 3, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22664384075889253,[2, 3, 10, 1, 4, 7, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6331836328447113,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9149609848372286,[2, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11198600248988460,[4, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn110 : CornerProof.Search := (.branch (1,1) .done .done)
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨21203,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨26016664474245154,[0, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨25960790317793236,[2, 3, 10, 1, 4, 7, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7252766044689072,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12827373201200473,[4, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := (.branch (2,1) (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done) .done)
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨21203,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn11 : WormCoverage.split cn11.box 2 (7074237752028440) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 2 (7074237752028440) splitn11 arean110 arean111
def cn1 : Cut := ⟨21203,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-16318180760227671) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-16318180760227671) splitn1 arean10 arean11
def cn : Cut := ⟨21203,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree21203
