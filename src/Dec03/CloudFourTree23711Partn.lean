import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23711
def cn000 : Cut := ⟨23711,[(61899580330248853,62194340236583371),(312592880667756704,313035020527258482),(5305678314021330,5526748243772218),(16318180760227669,16488161809813373),(-6996342021120067,-6861796982252374),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨34816092422372680,[0, 9, 6, 2, 7, 10, 3, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨27448668112904116,[0, 9, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9633073566565214,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨159759936085926,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨23711,[(61899580330248853,62194340236583371),(312592880667756704,313035020527258482),(5305678314021330,5526748243772218),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨34039225945564824,[0, 9, 6, 2, 7, 10, 3, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨29131792127252776,[0, 9, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5832337803234232,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3054238161876104,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨23711,[(61899580330248853,62194340236583371),(312592880667756704,313035020527258482),(5305678314021330,5526748243772218),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn00 : WormCoverage.split cn00.box 4 (-6861796982252374) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 4 (-6861796982252374) splitn00 arean000 arean001
def cn010 : Cut := ⟨23711,[(61899580330248853,62194340236583371),(312592880667756704,313035020527258482),(5526748243772218,5747818173523107),(16318180760227669,16488161809813373),(-6996342021120067,-6861796982252374),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨72057594037927936,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨23711,[(61899580330248853,62194340236583371),(312592880667756704,313035020527258482),(5526748243772218,5747818173523107),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨72057594037927936,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨23711,[(61899580330248853,62194340236583371),(312592880667756704,313035020527258482),(5526748243772218,5747818173523107),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn01 : WormCoverage.split cn01.box 4 (-6861796982252374) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 4 (-6861796982252374) splitn01 arean010 arean011
def cn0 : Cut := ⟨23711,[(61899580330248853,62194340236583371),(312592880667756704,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (5526748243772218) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (5526748243772218) splitn0 arean00 arean01
def cn100 : Cut := ⟨23711,[(62194340236583371,62489100142917890),(312592880667756704,313035020527258482),(5305678314021330,5526748243772218),(16318180760227669,16488161809813373),(-6996342021120067,-6861796982252374),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨21674168329670875,[0, 9, 6, 2, 7, 10, 3, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨15352360964064362,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9643750461053514,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7866687835221319,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7866687834091384,[0, 9, 6, 2, 7, 10, 1, 3, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5655156920493098,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2166353853219717,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1832427840113667,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨23711,[(62194340236583371,62489100142917890),(312592880667756704,313035020527258482),(5305678314021330,5526748243772218),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨26284173972622566,[0, 9, 6, 2, 7, 10, 1, 3, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15387616529095804,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13588746391167886,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13487942719506752,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2492395888053474,[0, 9, 6, 2, 7, 10, 3, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨816718537481454,[0, 9, 6, 2, 7, 10, 1, 3, 11, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 4 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal))⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨23711,[(62194340236583371,62489100142917890),(312592880667756704,313035020527258482),(5305678314021330,5526748243772218),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn10 : WormCoverage.split cn10.box 4 (-6861796982252374) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 4 (-6861796982252374) splitn10 arean100 arean101
def cn110 : Cut := ⟨23711,[(62194340236583371,62489100142917890),(312592880667756704,313035020527258482),(5526748243772218,5747818173523107),(16318180760227669,16488161809813373),(-6996342021120067,-6861796982252374),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨34065154587173492,[0, 9, 6, 2, 7, 10, 1, 3, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17331380200500000,[0, 9, 7, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨7106913445968000,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4690273491023297,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3393655004552776,[0, 9, 2, 7, 10, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨2863247433198773,[0, 9, 6, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1474941081828911,[0, 9, 7, 1, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1048056816677756,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨83971977004931,[0, 9, 6, 2, 7, 10, 3, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨23711,[(62194340236583371,62489100142917890),(312592880667756704,313035020527258482),(5526748243772218,5747818173523107),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨38900477063696011,[0, 9, 6, 2, 7, 10, 1, 3, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13025982029627530,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10978823240818022,[0, 9, 7, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨4035676765256464,[0, 9, 7, 1, 3, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2588271493317365,[0, 9, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2528363445212544,[0, 9, 7, 1, 3, 5, 12]⟩,.terminal⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨23711,[(62194340236583371,62489100142917890),(312592880667756704,313035020527258482),(5526748243772218,5747818173523107),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn11 : WormCoverage.split cn11.box 4 (-6861796982252374) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 4 (-6861796982252374) splitn11 arean110 arean111
def cn1 : Cut := ⟨23711,[(62194340236583371,62489100142917890),(312592880667756704,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (5526748243772218) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (5526748243772218) splitn1 arean10 arean11
def cn : Cut := ⟨23711,[(61899580330248853,62489100142917890),(312592880667756704,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn : WormCoverage.split cn.box 0 (62194340236583371) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 0 (62194340236583371) splitn arean0 arean1
end FifthStrict.CloudFourTree23711
