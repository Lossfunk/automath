import DataRow1
namespace StanleyGraph
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
private theorem pc1_0 : (List.range' 0 64).all (pathOk row1)=true := by rfl
private theorem pc1_64 : (List.range' 64 64).all (pathOk row1)=true := by rfl
private theorem pc1_128 : (List.range' 128 64).all (pathOk row1)=true := by rfl
private theorem pc1_192 : (List.range' 192 64).all (pathOk row1)=true := by rfl
private theorem pc1_256 : (List.range' 256 64).all (pathOk row1)=true := by rfl
private theorem pc1_320 : (List.range' 320 64).all (pathOk row1)=true := by rfl
private theorem pc1_384 : (List.range' 384 64).all (pathOk row1)=true := by rfl
private theorem pc1_448 : (List.range' 448 64).all (pathOk row1)=true := by rfl
private theorem pc1_512 : (List.range' 512 64).all (pathOk row1)=true := by rfl
private theorem pc1_576 : (List.range' 576 64).all (pathOk row1)=true := by rfl
private theorem pc1_640 : (List.range' 640 64).all (pathOk row1)=true := by rfl
private theorem pc1_704 : (List.range' 704 64).all (pathOk row1)=true := by rfl
private theorem pc1_768 : (List.range' 768 64).all (pathOk row1)=true := by rfl
private theorem pc1_832 : (List.range' 832 64).all (pathOk row1)=true := by rfl
private theorem pc1_896 : (List.range' 896 64).all (pathOk row1)=true := by rfl
private theorem pc1_960 : (List.range' 960 12).all (pathOk row1)=true := by rfl
theorem checkedPath1 : ∀ i<972, (pathOk row1) i=true := by
  intro i hi
  by_cases h0 : i<64
  · exact chunk_sound pc1_0 (by omega) (by omega)
  by_cases h64 : i<128
  · exact chunk_sound pc1_64 (by omega) (by omega)
  by_cases h128 : i<192
  · exact chunk_sound pc1_128 (by omega) (by omega)
  by_cases h192 : i<256
  · exact chunk_sound pc1_192 (by omega) (by omega)
  by_cases h256 : i<320
  · exact chunk_sound pc1_256 (by omega) (by omega)
  by_cases h320 : i<384
  · exact chunk_sound pc1_320 (by omega) (by omega)
  by_cases h384 : i<448
  · exact chunk_sound pc1_384 (by omega) (by omega)
  by_cases h448 : i<512
  · exact chunk_sound pc1_448 (by omega) (by omega)
  by_cases h512 : i<576
  · exact chunk_sound pc1_512 (by omega) (by omega)
  by_cases h576 : i<640
  · exact chunk_sound pc1_576 (by omega) (by omega)
  by_cases h640 : i<704
  · exact chunk_sound pc1_640 (by omega) (by omega)
  by_cases h704 : i<768
  · exact chunk_sound pc1_704 (by omega) (by omega)
  by_cases h768 : i<832
  · exact chunk_sound pc1_768 (by omega) (by omega)
  by_cases h832 : i<896
  · exact chunk_sound pc1_832 (by omega) (by omega)
  by_cases h896 : i<960
  · exact chunk_sound pc1_896 (by omega) (by omega)
  exact chunk_sound pc1_960 (by omega) (by omega)

theorem checkedBalls1 : ∀ b≤5, getB row1 b=ball row1 b := by
  intro b hb
  interval_cases b <;> rfl

end StanleyGraph
