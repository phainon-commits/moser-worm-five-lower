import Cloud.Middle.SnapshotCoverage
import Cloud.Middle.NativeToFifthGroup00
import Cloud.Middle.NativeToFifthGroup01
import Cloud.Middle.NativeToFifthGroup02
import Cloud.Middle.NativeToFifthGroup03
import Cloud.Middle.NativeToFifthGroup04
import Cloud.Middle.NativeToFifthGroup05
import Cloud.Middle.NativeToFifthGroup06
import Cloud.Middle.NativeToFifthGroup07
import Cloud.Middle.NativeToFifthGroup08
import Cloud.Middle.NativeToFifthGroup09
import Cloud.Middle.NativeToFifthGroup10
import Cloud.Middle.NativeToFifthGroup11
import Cloud.Middle.NativeToFifthGroup12
import Cloud.Middle.NativeToFifthGroup13
import Cloud.Middle.NativeToFifthGroup14
import Cloud.Middle.NativeToFifthGroup15
import Cloud.Middle.NativeToFifthGroup16
import Cloud.Middle.NativeToFifthGroup17
import Cloud.Middle.NativeToFifthGroup18
import Cloud.Middle.NativeToFifthGroup19
import Cloud.Middle.NativeToFifthGroup20
import Cloud.Middle.NativeToFifthGroup21
import Cloud.Middle.NativeToFifthGroup22
import Cloud.Middle.NativeToFifthGroup23
import Cloud.Middle.NativeToFifthGroup24
import Cloud.Middle.NativeToFifthGroup25
import Cloud.Middle.NativeToFifthGroup26
import Cloud.Middle.NativeToFifthGroup27
import Cloud.Middle.NativeToFifthGroup28
import Cloud.Middle.NativeToFifthGroup29
import Cloud.Middle.NativeToFifthGroup30
import Cloud.Middle.NativeToFifthGroup31
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open FifthStrict
namespace FifthStrict.CloudMiddle.NativeToFifthAll
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem shard_size : native3View.shardRows.size = 1024 := by native_decide
theorem forward (n : Nat) (hi : n < 1024)
    (id : Later.SourceId) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (eq : id.1 = n) (lookup : native3View.lookup id = some b)
    (inside : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  by_cases h0 : n < 32
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup00.forward n (by omega) h0 id b p w eq lookup inside
  by_cases h1 : n < 64
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup01.forward n (by omega) h1 id b p w eq lookup inside
  by_cases h2 : n < 96
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup02.forward n (by omega) h2 id b p w eq lookup inside
  by_cases h3 : n < 128
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup03.forward n (by omega) h3 id b p w eq lookup inside
  by_cases h4 : n < 160
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup04.forward n (by omega) h4 id b p w eq lookup inside
  by_cases h5 : n < 192
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup05.forward n (by omega) h5 id b p w eq lookup inside
  by_cases h6 : n < 224
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup06.forward n (by omega) h6 id b p w eq lookup inside
  by_cases h7 : n < 256
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup07.forward n (by omega) h7 id b p w eq lookup inside
  by_cases h8 : n < 288
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup08.forward n (by omega) h8 id b p w eq lookup inside
  by_cases h9 : n < 320
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup09.forward n (by omega) h9 id b p w eq lookup inside
  by_cases h10 : n < 352
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup10.forward n (by omega) h10 id b p w eq lookup inside
  by_cases h11 : n < 384
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup11.forward n (by omega) h11 id b p w eq lookup inside
  by_cases h12 : n < 416
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup12.forward n (by omega) h12 id b p w eq lookup inside
  by_cases h13 : n < 448
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup13.forward n (by omega) h13 id b p w eq lookup inside
  by_cases h14 : n < 480
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup14.forward n (by omega) h14 id b p w eq lookup inside
  by_cases h15 : n < 512
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup15.forward n (by omega) h15 id b p w eq lookup inside
  by_cases h16 : n < 544
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup16.forward n (by omega) h16 id b p w eq lookup inside
  by_cases h17 : n < 576
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup17.forward n (by omega) h17 id b p w eq lookup inside
  by_cases h18 : n < 608
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup18.forward n (by omega) h18 id b p w eq lookup inside
  by_cases h19 : n < 640
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup19.forward n (by omega) h19 id b p w eq lookup inside
  by_cases h20 : n < 672
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup20.forward n (by omega) h20 id b p w eq lookup inside
  by_cases h21 : n < 704
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup21.forward n (by omega) h21 id b p w eq lookup inside
  by_cases h22 : n < 736
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup22.forward n (by omega) h22 id b p w eq lookup inside
  by_cases h23 : n < 768
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup23.forward n (by omega) h23 id b p w eq lookup inside
  by_cases h24 : n < 800
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup24.forward n (by omega) h24 id b p w eq lookup inside
  by_cases h25 : n < 832
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup25.forward n (by omega) h25 id b p w eq lookup inside
  by_cases h26 : n < 864
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup26.forward n (by omega) h26 id b p w eq lookup inside
  by_cases h27 : n < 896
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup27.forward n (by omega) h27 id b p w eq lookup inside
  by_cases h28 : n < 928
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup28.forward n (by omega) h28 id b p w eq lookup inside
  by_cases h29 : n < 960
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup29.forward n (by omega) h29 id b p w eq lookup inside
  by_cases h30 : n < 992
  · exact FifthStrict.CloudMiddle.NativeToFifthGroup30.forward n (by omega) h30 id b p w eq lookup inside
  exact FifthStrict.CloudMiddle.NativeToFifthGroup31.forward n (by omega) hi id b p w eq lookup inside
theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : native3View.has (nativeCoord p)) : U4 < normArea5 p w ∨ fifth0View.has (nativeCoord p) := by
  obtain ⟨k,b,lookup,hit⟩ := inside
  have hi := part_lt lookup
  rw [shard_size] at hi
  exact forward k.1 hi k b p w rfl lookup hit
#print axioms carries
end FifthStrict.CloudMiddle.NativeToFifthAll
