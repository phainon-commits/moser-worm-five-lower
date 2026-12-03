import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23340
def cn000 : Cut := ⟨23340,[(61899580330248853,62194340236583371),(313919300246262037,314361440105763814),(5305678314021330,5526748243772218),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨23222871434452671,[0, 9, 6, 2, 7, 10, 3, 1, 11, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21339877914520432,[0, 9, 6, 2, 7, 10, 3, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14379986192348882,[0, 9, 2, 7, 10, 3, 1, 4, 5, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5847817927306488,[0, 9, 6, 2, 7, 3, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4749697984084381,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2517342585215082,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨23340,[(61899580330248853,62194340236583371),(313919300246262037,314361440105763814),(5526748243772218,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨72057594037927936,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨23340,[(61899580330248853,62194340236583371),(313919300246262037,314361440105763814),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn00 : WormCoverage.split cn00.box 2 (5526748243772218) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 2 (5526748243772218) splitn00 arean000 arean001
def cn01 : Cut := ⟨23340,[(61899580330248853,62194340236583371),(314361440105763814,314803579965265592),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 12, 0, 9, 6, 2, 7, 3]⟩,.terminal⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨23340,[(61899580330248853,62194340236583371),(313919300246262037,314803579965265592),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn0 : WormCoverage.split cn0.box 1 (314361440105763814) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 1 (314361440105763814) splitn0 arean00 arean01
def cn100 : Cut := ⟨23340,[(62194340236583371,62489100142917890),(313919300246262037,314361440105763814),(5305678314021330,5526748243772218),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨32502504396769558,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18651099991000960,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5824002332975006,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4200489955966260,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4129797569091589,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2754279021907184,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2216033949565800,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1779386820651579,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨23340,[(62194340236583371,62489100142917890),(313919300246262037,314361440105763814),(5526748243772218,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨20935791447760507,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20051338136494056,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13844922238603086,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11927672006517670,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4900517065072798,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨397353143479819,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨23340,[(62194340236583371,62489100142917890),(313919300246262037,314361440105763814),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn10 : WormCoverage.split cn10.box 2 (5526748243772218) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 2 (5526748243772218) splitn10 arean100 arean101
def cn110 : Cut := ⟨23340,[(62194340236583371,62489100142917890),(314361440105763814,314803579965265592),(5305678314021330,5526748243772218),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨41444817723719891,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13996280519084004,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12126204880821818,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4490290914302223,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨23340,[(62194340236583371,62489100142917890),(314361440105763814,314803579965265592),(5526748243772218,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨40052750613090596,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14478900124224968,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6729412686653128,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4105316775258239,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3932608478497561,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2758605360203444,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨23340,[(62194340236583371,62489100142917890),(314361440105763814,314803579965265592),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn11 : WormCoverage.split cn11.box 2 (5526748243772218) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 2 (5526748243772218) splitn11 arean110 arean111
def cn1 : Cut := ⟨23340,[(62194340236583371,62489100142917890),(313919300246262037,314803579965265592),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn1 : WormCoverage.split cn1.box 1 (314361440105763814) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 1 (314361440105763814) splitn1 arean10 arean11
def cn : Cut := ⟨23340,[(61899580330248853,62489100142917890),(313919300246262037,314803579965265592),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn : WormCoverage.split cn.box 0 (62194340236583371) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 0 (62194340236583371) splitn arean0 arean1
end FifthStrict.CloudFourTree23340
