import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37615
def cn00000 : Cut := ⟨37615,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def fn00000 : AnnotatedLeaf := [⟨⟨36053592558363642,[0, 9, 2, 10, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20022492009198996,[12, 0, 9, 8, 2, 5, 10, 3, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9165720851778444,[0, 9, 2, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4586810664258808,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2228977954328046,[0, 9, 2, 5, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn00000 : CornerProof.Search := .done
theorem checkn00000 : CornerKernel.rawCheck fn00000 tn00000 cn00000.box = true := by decide +kernel
theorem arean00000 : StrictCut cn00000 := physical cn00000 fn00000 tn00000 checkn00000
def cn00001 : Cut := ⟨37615,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def fn00001 : AnnotatedLeaf := [⟨⟨25007909140442880,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15335451219319040,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13007125721935104,[12, 0, 9, 8, 2, 5, 10, 3, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11099799783222784,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6706592011739136,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨900716161268992,[7, 12, 0, 8, 2, 5, 1, 11]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn00001 : CornerProof.Search := (.branch (2,3) (.branch (1,3) (.branch (2,0) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done) .done) .done)
theorem checkn00001 : CornerKernel.rawCheck fn00001 tn00001 cn00001.box = true := by decide +kernel
theorem arean00001 : StrictCut cn00001 := physical cn00001 fn00001 tn00001 checkn00001
def cn0000 : Cut := ⟨37615,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0000 : WormCoverage.split cn0000.box 4 (-6996342021120067) = some (cn00000.box,cn00001.box) := by decide +kernel
theorem arean0000 : StrictCut cn0000 :=
  CloudFourSplit.join cn0000 cn00000 cn00001 4 (-6996342021120067) splitn0000 arean00000 arean00001
def cn0001 : Cut := ⟨37615,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def fn0001 : AnnotatedLeaf := [⟨⟨25007909140442880,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15335451219319040,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13007125721935104,[12, 0, 9, 8, 2, 5, 10, 3, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11099799783222784,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6706592011739136,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨900716161268992,[7, 12, 0, 8, 2, 5, 1, 11]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn0001 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn0001 : CornerKernel.rawCheck fn0001 tn0001 cn0001.box = true := by decide +kernel
theorem arean0001 : StrictCut cn0001 := physical cn0001 fn0001 tn0001 checkn0001
def cn000 : Cut := ⟨37615,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
theorem splitn000 : WormCoverage.split cn000.box 5 (6119317785085375) = some (cn0000.box,cn0001.box) := by decide +kernel
theorem arean000 : StrictCut cn000 :=
  CloudFourSplit.join cn000 cn0000 cn0001 5 (6119317785085375) splitn000 arean0000 arean0001
def cn001 : Cut := ⟨37615,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨25007909140442880,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15335451219319040,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13007125721935104,[12, 0, 9, 8, 2, 5, 10, 3, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11099799783222784,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6706592011739136,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨900716161268992,[7, 12, 0, 8, 2, 5, 1, 11]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨37615,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn00 : WormCoverage.split cn00.box 7 (3399620991714097) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 7 (3399620991714097) splitn00 arean000 arean001
def cn01 : Cut := ⟨37615,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨25007909140442880,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15335451219319040,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13007125721935104,[12, 0, 9, 8, 2, 5, 10, 3, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11099799783222784,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6706592011739136,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨900716161268992,[7, 12, 0, 8, 2, 5, 1, 11]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨37615,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (6189958033024885) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (6189958033024885) splitn0 arean00 arean01
def cn1 : Cut := ⟨37615,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨25007909140442880,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15335451219319040,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13007125721935104,[12, 0, 9, 8, 2, 5, 10, 3, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11099799783222784,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6706592011739136,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨900716161268992,[7, 12, 0, 8, 2, 5, 1, 11]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨37615,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 1 (86659412462348393) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 1 (86659412462348393) splitn arean0 arean1
end FifthStrict.CloudFourTree37615
