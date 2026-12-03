import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37051
def cn00 : Cut := ⟨37051,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨26576710807547136,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13688043474245888,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨158752817473024,[10, 1, 11, 4, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31634086938661888,[11, 7, 12, 0, 9, 8, 2, 5, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨37051,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨25393212222875111,[11, 7, 12, 0, 9, 8, 2, 5, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20185020055079884,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18109997437972956,[0, 9, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5548085769365486,[0, 9, 8, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨2821278552634499,[10, 1, 11, 4, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨37051,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨26576710807547136,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13688043474245888,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨158752817473024,[10, 1, 11, 4, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31634086938661888,[11, 7, 12, 0, 9, 8, 2, 5, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨37051,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
theorem splitn01 : WormCoverage.split cn01.box 7 (3399620991714097) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 7 (3399620991714097) splitn01 arean010 arean011
def cn0 : Cut := ⟨37051,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
theorem splitn0 : WormCoverage.split cn0.box 3 (15638256561884849) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 3 (15638256561884849) splitn0 arean00 arean01
def cn1 : Cut := ⟨37051,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨26576710807547136,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13688043474245888,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨158752817473024,[10, 1, 11, 4, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31634086938661888,[11, 7, 12, 0, 9, 8, 2, 5, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨37051,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-9687242798473938) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-9687242798473938) splitn arean0 arean1
end FifthStrict.CloudFourTree37051
