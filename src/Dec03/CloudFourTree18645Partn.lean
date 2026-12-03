import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18645
def cn0 : Cut := ⟨18645,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-6458161865649292,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨7301898148656936,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16446028386434739,[6, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23744581477457902,[6, 2, 7, 10, 1, 3, 4, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7065733563301917,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13391700014407073,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4107652447669365,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨18645,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,8842797190035550),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-2152720621883098)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨7301898148656936,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16446028386434739,[6, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23744581477457902,[6, 2, 7, 10, 1, 3, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7065733563301917,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13391700014407073,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4107652447669365,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨18645,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(8842797190035550,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-2152720621883098)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨7301898148656936,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16446028386434739,[6, 2, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23744581477457902,[6, 2, 7, 10, 1, 3, 4, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7065733563301917,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13391700014407073,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4107652447669365,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨18645,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-2152720621883098)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (8842797190035550) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (8842797190035550) splitn1 arean10 arean11
def cn : Cut := ⟨18645,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree18645
