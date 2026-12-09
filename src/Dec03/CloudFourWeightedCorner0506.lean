import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0506
def c32669 : Cut := ⟨32669,[(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]⟩
def f32669 : AnnotatedLeaf := [⟨⟨19277812552325837,[0, 8, 5, 3, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20783402224783189,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31996379260818909,[0, 9, 2, 5, 3, 10, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32669 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c32780 : Cut := ⟨32780,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-8159090380113836,-2719696793371279),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f32780 : AnnotatedLeaf := [⟨⟨27144769484649302,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38025853854232344,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6886970699046289,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32780 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (1,1) .done .done)))
def c32850 : Cut := ⟨32850,[(61015300611245298,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,-1189867347099935),(-538180155470775,-403635116603082)]⟩
def f32850 : AnnotatedLeaf := [⟨⟨28625536757112468,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨10782376850850939,[2, 7, 1, 11, 8, 4, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨32649680429964528,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t32850 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)
def c32942 : Cut := ⟨32942,[(61310060517579817,63668139768255964),(334257733783343802,337794852659358022),(6189958033024885,7074237752028440),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f32942 : AnnotatedLeaf := [⟨⟨12031939334450475,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨13050916148034356,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46974738555443104,[0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32942 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)
def c32948 : Cut := ⟨32948,[(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,5526748243772218),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f32948 : AnnotatedLeaf := [⟨⟨22852706742022565,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37812541254198708,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11392346041706661,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32948 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c33092 : Cut := ⟨33092,[(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33092 : AnnotatedLeaf := [⟨⟨24694576595775970,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18338278227362455,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨29024739214789509,[0, 6, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t33092 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)
def c33104 : Cut := ⟨33104,[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,-180762959827605)]⟩
def f33104 : AnnotatedLeaf := [⟨⟨21866966421631085,[2, 10, 1, 11, 5, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨8733725120926743,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨41456902495370107,[2, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33104 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c33228 : Cut := ⟨33228,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,10611356628042660),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f33228 : AnnotatedLeaf := [⟨⟨21013510152950373,[0, 7, 10, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨12914731042297562,[0, 7, 10, 11, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38129352842679999,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩]
def t33228 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)
def cuts : List Cut := [c32669,c32780,c32850,c32942,c32948,c33092,c33104,c33228]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32669,t32669,c32669.box),(f32780,t32780,c32780.box),(f32850,t32850,c32850.box),(f32942,t32942,c32942.box),(f32948,t32948,c32948.box),(f33092,t33092,c33092.box),(f33104,t33104,c33104.box),(f33228,t33228,c33228.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32669 : FifthStrict.CornerKernel.rawCheck f32669 t32669 c32669.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32669 : StrictCut c32669 := physical c32669 f32669 t32669 check32669
theorem check32780 : FifthStrict.CornerKernel.rawCheck f32780 t32780 c32780.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32780 : StrictCut c32780 := physical c32780 f32780 t32780 check32780
theorem check32850 : FifthStrict.CornerKernel.rawCheck f32850 t32850 c32850.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32850 : StrictCut c32850 := physical c32850 f32850 t32850 check32850
theorem check32942 : FifthStrict.CornerKernel.rawCheck f32942 t32942 c32942.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32942 : StrictCut c32942 := physical c32942 f32942 t32942 check32942
theorem check32948 : FifthStrict.CornerKernel.rawCheck f32948 t32948 c32948.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32948 : StrictCut c32948 := physical c32948 f32948 t32948 check32948
theorem check33092 : FifthStrict.CornerKernel.rawCheck f33092 t33092 c33092.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33092 : StrictCut c33092 := physical c33092 f33092 t33092 check33092
theorem check33104 : FifthStrict.CornerKernel.rawCheck f33104 t33104 c33104.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33104 : StrictCut c33104 := physical c33104 f33104 t33104 check33104
theorem check33228 : FifthStrict.CornerKernel.rawCheck f33228 t33228 c33228.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33228 : StrictCut c33228 := physical c33228 f33228 t33228 check33228
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32669
  · exact area32780
  · exact area32850
  · exact area32942
  · exact area32948
  · exact area33092
  · exact area33104
  · exact area33228
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0506
