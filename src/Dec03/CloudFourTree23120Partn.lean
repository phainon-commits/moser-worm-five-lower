import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23120
def cn0 : Cut := ⟨23120,[(61310060517579817,63668139768255964),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨25007909140442880,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15335451219319040,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13007125721935104,[12, 0, 9, 8, 2, 5, 10, 3, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11099799783222784,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6706592011739136,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨900716161268992,[7, 12, 0, 8, 2, 5, 1, 11]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨23120,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨31510863085611500,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16862497298190332,[0, 9, 8, 2, 5, 10, 1, 3, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11169398326087474,[0, 9, 8, 2, 5, 3, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5055829401190962,[0, 8, 2, 5, 10, 1, 3, 11, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4932937840489965,[0, 9, 2, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2526068086357703,[0, 8, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨23120,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5747818173523107,6189958033024885),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨25007909140442880,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15335451219319040,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13007125721935104,[12, 0, 9, 8, 2, 5, 10, 3, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11099799783222784,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6706592011739136,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨900716161268992,[7, 12, 0, 8, 2, 5, 1, 11]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨23120,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn10 : WormCoverage.split cn10.box 2 (5747818173523107) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 2 (5747818173523107) splitn10 arean100 arean101
def cn11 : Cut := ⟨23120,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨25007909140442880,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15335451219319040,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13007125721935104,[12, 0, 9, 8, 2, 5, 10, 3, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11099799783222784,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6706592011739136,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨900716161268992,[7, 12, 0, 8, 2, 5, 1, 11]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨23120,[(61310060517579817,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (6189958033024885) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (6189958033024885) splitn1 arean10 arean11
def cn : Cut := ⟨23120,[(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 1 (90196531338362613) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 1 (90196531338362613) splitn arean0 arean1
end FifthStrict.CloudFourTree23120
