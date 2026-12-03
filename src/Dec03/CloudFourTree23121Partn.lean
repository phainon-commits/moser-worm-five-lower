import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23121
def cn00 : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨8993821321228288,[7, 12, 0, 9, 8, 2, 5, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17847235527517952,[10, 1, 3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11248751224945408,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24829792335472896,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨717915358517248,[10, 1, 11, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8420078270246144,[3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2690900777353873,-2421810699618486)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨8993821321228288,[7, 12, 0, 9, 8, 2, 5, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17847235527517952,[10, 1, 3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11248751224945408,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24829792335472896,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨717915358517248,[10, 1, 11, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8420078270246144,[3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done .done))
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2421810699618486,-2152720621883098)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨20725788417283698,[0, 9, 8, 2, 5, 1, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15364636605184052,[0, 8, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14363414654224914,[0, 9, 8, 2, 5, 3, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11647404858132860,[0, 8, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9956349503102412,[0, 8, 2, 5, 10, 3, 1, 11, 4, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
theorem splitn01 : WormCoverage.split cn01.box 8 (-2421810699618486) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 8 (-2421810699618486) splitn01 arean010 arean011
def cn0 : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (-2690900777353873) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (-2690900777353873) splitn0 arean00 arean01
def cn10 : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨8993821321228288,[7, 12, 0, 9, 8, 2, 5, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17847235527517952,[10, 1, 3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11248751224945408,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24829792335472896,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨717915358517248,[10, 1, 11, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8420078270246144,[3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2690900777353873,-2421810699618486)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨8993821321228288,[7, 12, 0, 9, 8, 2, 5, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17847235527517952,[10, 1, 3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11248751224945408,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24829792335472896,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨717915358517248,[10, 1, 11, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8420078270246144,[3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2421810699618486,-2152720621883098)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨37453744357722288,[0, 8, 2, 5, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21961933151629188,[0, 9, 8, 2, 5, 10, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨12641916528576460,[0, 9, 8, 2, 5, 3, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
theorem splitn11 : WormCoverage.split cn11.box 8 (-2421810699618486) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 8 (-2421810699618486) splitn11 arean110 arean111
def cn1 : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (-2690900777353873) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (-2690900777353873) splitn1 arean10 arean11
def cn : Cut := ⟨23121,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 3 (16998104958570488) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (16998104958570488) splitn arean0 arean1
end FifthStrict.CloudFourTree23121
